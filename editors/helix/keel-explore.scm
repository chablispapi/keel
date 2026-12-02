;; keel-explore: browse keelc's structure from Helix, with spec/tour.md as the guide.
;;
;;   :keel-map          the module map (keel-map.sh): each module's entry point, its header
;;                      comment, what it imports and what imports it
;;   :keel-trace [REV]  the commits that touched ref/src; with REV, that commit's diff
;;   :keel-open         in any buffer (spec/tour.md, say), open the ref/…:N link under the
;;                      cursor, or the nearest one on its line, in the other split
;;
;; Both open the *keel* pane in a vertical split. In it, Enter (:keel-follow) jumps to the
;; module, commit or diff line under the cursor in the other split, b goes back from a commit to
;; the list, and q closes the pane. A diff line jumps to its line as of that commit, so in an
;; older commit it lands near the code, not on it.
;;
;; Needs the Steel build of Helix (hx-agda); editors/helix/README.md has the setup.

(require "helix/editor.scm")
(require "helix/misc.scm")
(require "helix/static.scm")
(require (prefix-in cmd. "helix/commands.scm"))
(require-builtin helix/core/text as text.)
(require-builtin steel/process)
(require "steel/result")
(require (only-in "helix/keymaps.scm" keymap *reverse-buffer-map-insert*))
(keymap (buffer "*keel*") (normal (ret ":keel-follow") (b ":keel-back") (q ":keel-close")))
(provide keel-map keel-trace keel-follow keel-back keel-close keel-open)

(define pane-doc #f)
(define root #f)   ; the repository's root: paths in the pane are relative to it
(define mode 'map) ; what the pane shows: 'map, 'log or 'commit

(define (sh script)
  (define b (command "sh" (list "-c" script)))
  (with-stdout-piped b)
  (unwrap-ok (wait->stdout (unwrap-ok (spawn-process b)))))

;; Run a shell script from the repository root and put its output (stderr too) in the pane.
(define (show! script new-mode)
  (define out (split-many (trim (sh (string-append
    "cd \"$(git rev-parse --show-toplevel 2>/dev/null)\" && [ -d ref/src/Keel ] || "
    "{ echo 'not inside the Keel repository'; exit 1; }; "
    "f=\"${TMPDIR:-/tmp}/keel-explore.txt\"; pwd; echo \"$f\"; { " script "; } > \"$f\" 2>&1"))) "\n"))
  (when (< (length out) 2) (error (car out)))
  (set! root (car out))
  (set! mode new-mode)
  (cond [(and pane-doc (editor-doc-exists? pane-doc))
         (let ([view (editor-doc-in-view? pane-doc)])
           (if view (editor-set-focus! view) (editor-switch-action! pane-doc (Action/VerticalSplit))))
         (editor-document-reload pane-doc)]
        [else (cmd.vsplit (cadr out))
              (set! pane-doc (editor->doc-id (editor-focus)))
              (set-scratch-buffer-name! "*keel*")
              (*reverse-buffer-map-insert* (doc-id->usize pane-doc) "*keel*")])
  (cmd.goto "1"))

(define (hash? s)
  (and (>= (string-length s) 7)
       (equal? (filter (lambda (c) (not (string-contains? "0123456789abcdef" (string c)))) (string->list s))
               '())))

;;@doc
;; Show keelc's module map in the *keel* pane.
(define (keel-map) (show! "sh editors/helix/keel-map.sh" 'map))

;;@doc
;; Show the commits that touched ref/src, or with a revision, that commit's diff.
(define (keel-trace . args)
  (cond [(null? args)
         (show! "echo 'Commits that changed the compiler. Enter shows one; spec/tour.md §9 suggests four.'; echo; git log --date=short --format='%h %ad %s' -- ref/src" 'log)]
        [(hash? (car args)) (show! (string-append "git show --stat -p --date=short " (car args)) 'commit)]
        [else (error "keel-trace takes an abbreviated commit hash")]))

;;@doc
;; From a commit's diff, back to the list of commits.
(define (keel-back) (when (equal? mode 'commit) (keel-trace)))

;;@doc
;; Close the *keel* pane.
(define (keel-close)
  (when (and pane-doc (equal? (editor->doc-id (editor-focus)) pane-doc)) (wclose)))

(define (pane-lines) (split-many (text.rope->string (editor->text pane-doc)) "\n"))
(define (cursor-line)
  (text.rope-char->line (editor->text pane-doc) (range-head (selection->primary-range (current-selection-object)))))

;; The first ref/…:N on a line, as (path N).
(define (link-in line)
  (let loop ([ts (split-whitespace line)])
    (cond [(null? ts) #f]
          [(and (starts-with? (car ts) "ref/") (string-contains? (car ts) ":"))
           (let ([parts (split-many (car ts) ":")]) (list (car parts) (string->number (cadr parts))))]
          [else (loop (cdr ts))])))

;; In the map, a line belongs to the module whose link is at or above it.
(define (link-above lines n)
  (if (< n 0) #f (or (link-in (list-ref lines n)) (link-above lines (- n 1)))))

;; The file of the diff section that line i is in.
(define (file-above lines i)
  (cond [(< i 0) (error "Not inside a file's diff")]
        [(starts-with? (list-ref lines i) "+++ b/")
         (let ([l (list-ref lines i)]) (substring l 6 (string-length l)))]
        [(starts-with? (list-ref lines i) "+++ ") (error "This file was deleted")]
        [else (file-above lines (- i 1))]))

;; Whether line n is in the --stat summary, which comes before the first file's diff.
(define (before-diffs? lines n)
  (let loop ([i 0])
    (cond [(> i n) #t]
          [(starts-with? (list-ref lines i) "diff --git") #f]
          [else (loop (+ i 1))])))

;; In a commit's diff, the (path N) a line stands for: a --stat line is its file, a hunk line
;; is the hunk's start on the new side plus the new-side lines above it in the hunk.
(define (diff-target lines n)
  (define line (list-ref lines n))
  (cond
    [(and (string-contains? line " | ") (before-diffs? lines n)) (list (car (split-whitespace line)) 1)]
    [(starts-with? line "+++ b/") (list (substring line 6 (string-length line)) 1)]
    [else
     (let loop ([i n] [offset 0])
       (define l (list-ref lines i))
       (cond
         [(starts-with? l "@@")
          (let* ([new (list-ref (split-whitespace l) 2)]
                 [start (string->number (car (split-many (substring new 1 (string-length new)) ",")))])
            (list (file-above lines i) (+ start offset)))]
         [(or (< i 1) (starts-with? l "diff --git")) (error "Not inside a diff hunk")]
         [else (loop (- i 1) (if (or (= i n) (starts-with? l "-")) offset (+ offset 1)))]))]))

;; Every ref/…:N on a line, as (start end path N).
(define (links-in line)
  (define len (string-length line))
  (define (stop? c) (or (char-whitespace? c) (string-contains? "),`;" (string c))))
  (let loop ([i 0] [acc '()])
    (cond [(> (+ i 4) len) (reverse acc)]
          [(equal? (substring line i (+ i 4)) "ref/")
           (let* ([end (let find ([j i]) (if (or (= j len) (stop? (string-ref line j))) j (find (+ j 1))))]
                  [parts (split-many (substring line i end) ":")]
                  [n (and (= (length parts) 2) (string->number (cadr parts)))])
             (loop end (if n (cons (list i end (car parts) n) acc) acc)))]
          [else (loop (+ i 1) acc)])))

;; The (path N) of the link on a line closest to column col.
(define (nearest-link line col)
  (let loop ([ls (links-in line)] [best #f] [dist 0])
    (if (null? ls)
        (and best (cddr best))
        (let* ([l (car ls)]
               [d (cond [(< col (car l)) (- (car l) col)] [(>= col (cadr l)) (+ 1 (- col (cadr l)))] [else 0])])
          (if (or (not best) (< d dist)) (loop (cdr ls) l d) (loop (cdr ls) best dist))))))

;; Open (path N) in the other split, or in a new one if there is no other.
(define (jump! target)
  (unless target (error "No ref/…:N link on this line"))
  (unless root (set! root (trim (sh "git rev-parse --show-toplevel"))))
  (define here (editor-focus))
  (rotate_view)
  (define path (string-append root "/" (car target)))
  (if (equal? (editor-focus) here) (cmd.vsplit path) (cmd.open path))
  (cmd.goto (number->string (cadr target)))
  (align_view_center))

;;@doc
;; Follow the *keel* pane's line under the cursor: a module, a commit, or a line of a diff.
(define (keel-follow)
  (unless (and pane-doc (equal? (editor->doc-id (editor-focus)) pane-doc))
    (error "Open the *keel* pane with :keel-map or :keel-trace first"))
  (define lines (pane-lines))
  (define n (cursor-line))
  (cond [(equal? mode 'map) (jump! (link-above lines n))]
        [(equal? mode 'log)
         (let ([ws (split-whitespace (list-ref lines n))])
           (if (and (not (null? ws)) (hash? (car ws))) (keel-trace (car ws)) (error "No commit on this line")))]
        [else (jump! (diff-target lines n))]))

;;@doc
;; Open the ref/…:N link under the cursor, or the nearest one on its line, in the other split.
(define (keel-open)
  (define rope (editor->text (editor->doc-id (editor-focus))))
  (define pos (range-head (selection->primary-range (current-selection-object))))
  (define n (text.rope-char->line rope pos))
  (jump! (nearest-link (list-ref (split-many (text.rope->string rope) "\n") n)
                       (- pos (text.rope-line->char rope n)))))
