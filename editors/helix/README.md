# Helix

`keel-explore.scm` helps you read the compiler. `:keel-map` shows its modules, and
`:keel-trace` lists the commits that changed it and their diffs. Both open in a pane next to
your code, and Enter jumps from a line in the pane to the source. `:keel-open` opens a
`ref/…:N` link from any buffer. `spec/tour.md` is the guide that goes with it, and it is
written as such links.

It is a Steel plugin, so it needs the Steel build of Helix (mattwparas/helix, branch
`steel-event-system`), for example the `hx-agda` launcher from helix-agda. Stock `hx` ignores
it.

Setup: in Helix's config directory (`~/.config/helix`), add to `helix.scm`

```scheme
(require "/path/to/fp/editors/helix/keel-explore.scm")
(provide keel-map keel-trace keel-follow keel-back keel-close keel-open)
```

and to `init.scm`

```scheme
(require (only-in "helix/keymaps.scm" keymap))
(keymap (global) (normal (space (x (m ":keel-map") (t ":keel-trace") (o ":keel-open")))))
```

Then, anywhere in the repository: `space x m` opens the map, `space x t` the commits, and
`space x o` the link under the cursor. In the pane, Enter follows a line, `b` goes back from a
commit to the list, and `q` closes it. `:keel-trace 38dcb6f` opens one commit directly.

`keel-map.sh` builds the map, and it also works on its own: `sh editors/helix/keel-map.sh`.

For the Haskell itself, Helix runs `haskell-language-server-wrapper` (from ghcup), which gives
`gd`, `gr`, `space k` and `space s`. HLS has to start in `ref/`. Helix's default Haskell
root markers (`Setup.hs`, `stack.yaml`, `cabal.project`) don't exist there, so Helix starts it
from the repository root, where it can't find the package and every `Keel.*` import fails.
Add the .cabal file as a root in `languages.toml`:

```toml
[[language]]
name = "haskell"
roots = ["Setup.hs", "stack.yaml", "cabal.project", "hie.yaml", "keel-ref.cabal"]
```

`gf` doesn't work for the tour's links: Helix resolves the path from the current file's
directory and ignores `:N`. Use `space x o` or `:open`.
