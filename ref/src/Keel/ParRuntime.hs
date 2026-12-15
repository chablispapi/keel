-- | Portable parallel runtime (Phase 1: work-first pthread pool, @par@, @parMap@) written
-- once against "Keel.Asm", shared by the macOS AArch64 and Linux x86-64 back ends.
-- Emitted only when a program uses parallelism ('Keel.Lower.usesParallel').
--
-- Thread context (@KeelCtx@, 752 bytes, pointed to by x28 on AArch64 / r15 on x86-64):
--   0: heap_ptr      8: heap_end     16: arena_base   24: arena_top
--  32: fl           40: handlers     48: stats[0..3]  80: freelists[0..64] + large[0..18]
--
-- ParTask (48 bytes, stack-allocated on the caller):
--   0: next          8: arg1 (closure g, or slice start)
--  16: arg2 (result rb, or slice end)
--  24: state (0 = queued, 1 = running, 2 = done)
--  32: extra (0 = par task, non-zero = MapShared*)
--
-- MapShared (40 bytes, stack-allocated on _keel_par_map's caller):
--   0: fn (closure f, MT)   8: xs (borrowed Array)   16: out (unique Array)
--  24: eInCode (0..7)      32: eOutKind (0..3)
module Keel.ParRuntime (ParAsm (..), ctxSize, maxWorkers, emitParRuntime) where

import Keel.Asm
import Keel.Runtime (incRef)

data ParAsm m = ParAsm
  { cCall :: String -> [Operand] -> m () -- ^ C-ABI call (0..4 args, result in A 0)
  , cStr :: String -> m String -- ^ intern a C string literal
  , divU :: Reg -> Reg -> Reg -> m () -- ^ unsigned division d = a / b (may clobber T 0–2)
  }

ctxSize :: Integer
ctxSize = 752 -- 80 + 8 * (65 + 19), 16-byte aligned

maxWorkers :: Integer
maxWorkers = 15

emitParRuntime :: Monad m => Asm m -> ParAsm m -> m ()
emitParRuntime a p = do
  mergeStats a
  poolInit a p
  poolShutdown a p
  workerLoop a p
  runTask a
  joinTask a p
  parFn a p
  parMapFn a p
  parMapSlice a
  spawnFn a p
  spawnBody a
  joinFn a p
  chanNewFn a p
  chanSendFn a p
  chanCloseFn a p
  chanRecvFn a p

-- | _keel_merge_stats: atomically add this thread's 4 stats counters into _keel_stats[0..3].
mergeStats :: Monad m => Asm m -> m ()
mergeStats a = do
  fn a "_keel_merge_stats"
  rtAddr a RtStats (T 4)
  addr a (T 5) "_keel_stats"
  let addOne off = do
        let skip = local a ("ms_skip_" ++ show off)
        load a Word (A 0) (T 4) off
        branch a Eq (A 0) (I 0) skip
        op a Add (A 1) (T 5) (I (toInteger off))
        atomicAdd64 a (T 0) (A 1) (A 0) (T 1) (T 2)
        label a skip
  addOne 0
  addOne 8
  addOne 16
  addOne 24
  ret a

-- | _keel_pool_init: initialize mutex/condvars and spawn worker pthreads.
-- Reads KEEL_THREADS env var (default 4, clamped to 1..16; spawns n-1 workers).
poolInit :: Monad m => Asm m -> ParAsm m -> m ()
poolInit a p = do
  fn a "_keel_pool_init"
  frame a 11 -- slot 0: nworkers, slot 1: i, slot 2: ctx ptr, slots 3..10: pthread_attr_t (64 bytes)
  -- Initialize mutex and condition variables.
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_init" [R (T 0), I 0]
  addr a (T 0) "_keel_pool_cv"
  cCall p "pthread_cond_init" [R (T 0), I 0]
  addr a (T 0) "_keel_pool_done_cv"
  cCall p "pthread_cond_init" [R (T 0), I 0]
  -- Determine thread count from KEEL_THREADS (default 4).
  envName <- cStr p "KEEL_THREADS"
  addr a (T 0) envName
  cCall p "getenv" [R (T 0)]
  mov a (T 1) (I 4)
  branch a Eq (A 0) (I 0) haveN
  cCall p "atoi" [R (A 0)]
  mov a (T 1) (I 1)
  branch a Lts (A 0) (R (T 1)) haveN
  mov a (T 1) (R (A 0))
  mov a (T 2) (I (maxWorkers + 1))
  branch a Leu (T 1) (R (T 2)) haveN
  mov a (T 1) (R (T 2))
  label a haveN
  op a Sub (T 1) (T 1) (I 1) -- nworkers = totalThreads - 1
  addr a (T 0) "_keel_pool_nworkers"
  store a Word (T 1) (T 0) 0
  store a Word (T 1) Sp (slot a 0)
  mov a (T 2) (I 0)
  store a Word (T 2) Sp (slot a 1)
  addr a (T 3) "_keel_worker_ctxs"
  store a Word (T 3) Sp (slot a 2)
  -- Configure an 8 MiB stack for worker pthreads (macOS defaults secondary pthreads to 512 KiB).
  op a Add (T 0) Sp (I (toInteger (slot a 3)))
  cCall p "pthread_attr_init" [R (T 0)]
  op a Add (T 0) Sp (I (toInteger (slot a 3)))
  cCall p "pthread_attr_setstacksize" [R (T 0), I (8 * 1024 * 1024)]
  label a loop
  load a Word (T 0) Sp (slot a 1) -- i
  load a Word (T 1) Sp (slot a 0) -- nworkers
  branch a Geu (T 0) (R (T 1)) done
  -- Initialize worker i's KeelCtx: arena_base = -1, fl = &ctx->freelists[0].
  load a Word (T 2) Sp (slot a 2) -- ctx
  mov a (T 3) (I (-1))
  store a Word (T 3) (T 2) 16 -- arena_base = -1
  op a Add (T 3) (T 2) (I 80)
  store a Word (T 3) (T 2) 32 -- fl = &freelists[0]
  -- pthread_create(&_keel_pool_tids[i], &attr, _keel_worker_entry, ctx)
  addr a (T 3) "_keel_pool_tids"
  addScaled a (T 5) (T 3) (T 0) 3
  op a Add (T 1) Sp (I (toInteger (slot a 3)))
  addr a (T 4) "_keel_worker_entry"
  cCall p "pthread_create" [R (T 5), R (T 1), R (T 4), R (T 2)]
  -- Advance i and ctx += ctxSize
  load a Word (T 0) Sp (slot a 1)
  op a Add (T 0) (T 0) (I 1)
  store a Word (T 0) Sp (slot a 1)
  load a Word (T 2) Sp (slot a 2)
  op a Add (T 2) (T 2) (I ctxSize)
  store a Word (T 2) Sp (slot a 2)
  jump a loop
  label a done
  op a Add (T 0) Sp (I (toInteger (slot a 3)))
  cCall p "pthread_attr_destroy" [R (T 0)]
  unframe a 11
  ret a
  where
    haveN = local a "pinit_n"
    loop = local a "pinit_loop"
    done = local a "pinit_done"

-- | _keel_pool_shutdown: stop workers, join them, and merge main's stats into _keel_stats.
poolShutdown :: Monad m => Asm m -> ParAsm m -> m ()
poolShutdown a p = do
  fn a "_keel_pool_shutdown"
  frame a 2 -- slot 0: nworkers, slot 1: i
  loadSym a (T 0) "_keel_pool_nworkers"
  store a Word (T 0) Sp (slot a 0)
  branch a Eq (T 0) (I 0) mergeMain
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_lock" [R (T 0)]
  addr a (T 0) "_keel_pool_stop"
  mov a (T 1) (I 1)
  store a Word (T 1) (T 0) 0
  addr a (T 0) "_keel_pool_cv"
  cCall p "pthread_cond_broadcast" [R (T 0)]
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_unlock" [R (T 0)]
  mov a (T 0) (I 0)
  store a Word (T 0) Sp (slot a 1)
  label a loop
  load a Word (T 0) Sp (slot a 1)
  load a Word (T 1) Sp (slot a 0)
  branch a Geu (T 0) (R (T 1)) mergeMain
  addr a (T 2) "_keel_pool_tids"
  loadIx a (T 3) (T 2) (T 0) 3
  cCall p "pthread_join" [R (T 3), I 0]
  load a Word (T 0) Sp (slot a 1)
  op a Add (T 0) (T 0) (I 1)
  store a Word (T 0) Sp (slot a 1)
  jump a loop
  label a mergeMain
  call a "_keel_merge_stats"
  unframe a 2
  ret a
  where
    loop = local a "pshut_loop"
    mergeMain = local a "pshut_merge"

-- | _keel_worker_loop: run by each worker pthread (after trampoline installs KeelCtx).
workerLoop :: Monad m => Asm m -> ParAsm m -> m ()
workerLoop a p = do
  fn a "_keel_worker_loop"
  frame a 1 -- slot 0: task
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_lock" [R (T 0)]
  label a loop
  loadSym a (T 0) "_keel_pool_head"
  branch a Eq (T 0) (I 0) empty
  -- Pop task from head and mark running (state = 1).
  load a Word (T 1) (T 0) 0
  addr a (T 2) "_keel_pool_head"
  store a Word (T 1) (T 2) 0
  mov a (T 1) (I 1)
  store a Word (T 1) (T 0) 24
  store a Word (T 0) Sp (slot a 0)
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_unlock" [R (T 0)]
  load a Word (A 0) Sp (slot a 0)
  call a "_keel_run_task"
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_lock" [R (T 0)]
  load a Word (T 0) Sp (slot a 0)
  mov a (T 1) (I 2)
  store a Word (T 1) (T 0) 24 -- state = done
  addr a (T 0) "_keel_pool_done_cv"
  cCall p "pthread_cond_broadcast" [R (T 0)]
  jump a loop
  label a empty
  loadSym a (T 0) "_keel_pool_stop"
  branch a Ne (T 0) (I 0) exit
  addr a (T 0) "_keel_pool_cv"
  addr a (T 1) "_keel_pool_mu"
  cCall p "pthread_cond_wait" [R (T 0), R (T 1)]
  jump a loop
  label a exit
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_unlock" [R (T 0)]
  call a "_keel_merge_stats"
  unframe a 1
  ret a
  where
    loop = local a "wloop_top"
    empty = local a "wloop_empty"
    exit = local a "wloop_exit"

-- | _keel_run_task: A 0 = ParTask*. Executes either a par closure or a parMap slice.
runTask :: Monad m => Asm m -> m ()
runTask a = do
  fn a "_keel_run_task"
  load a Word (T 0) (A 0) 32 -- extra
  branch a Ne (T 0) (I 0) slice
  frame a 1
  store a Word (A 0) Sp (slot a 0)
  load a Word (A 0) (A 0) 8 -- closure g
  mov a (A 1) (I 0) -- UnitLit
  load a Word (T 0) (A 0) 0 -- code pointer
  callReg a (T 0)
  load a Word (T 0) Sp (slot a 0)
  store a Word (A 0) (T 0) 16 -- task->arg2 = result
  unframe a 1
  ret a
  label a slice
  -- Tail-call _keel_par_map_slice(shared, start, end)
  load a Word (A 1) (A 0) 8 -- start
  load a Word (A 2) (A 0) 16 -- end
  mov a (A 0) (R (T 0)) -- MapShared*
  jump a "_keel_par_map_slice"
  where
    slice = local a "rtask_slice"

-- | _keel_join_task: A 0 = ParTask*. Waits until task->state == 2, executing the task
-- inline if still queued or helping with other queued tasks while a worker runs it.
joinTask :: Monad m => Asm m -> ParAsm m -> m ()
joinTask a p = do
  fn a "_keel_join_task"
  frame a 2 -- slot 0: task, slot 1: helped task
  store a Word (A 0) Sp (slot a 0)
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_lock" [R (T 0)]
  label a loop
  load a Word (T 0) Sp (slot a 0)
  load a Word (T 1) (T 0) 24 -- state
  mov a (T 2) (I 2)
  branch a Eq (T 1) (R (T 2)) doneUnlock
  branch a Eq (T 1) (I 0) stealSelf
  -- state == 1 (a worker is running our task): help with another queued task if available.
  loadSym a (T 0) "_keel_pool_head"
  branch a Eq (T 0) (I 0) wait
  load a Word (T 1) (T 0) 0
  addr a (T 2) "_keel_pool_head"
  store a Word (T 1) (T 2) 0
  mov a (T 1) (I 1)
  store a Word (T 1) (T 0) 24
  store a Word (T 0) Sp (slot a 1)
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_unlock" [R (T 0)]
  load a Word (A 0) Sp (slot a 1)
  call a "_keel_run_task"
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_lock" [R (T 0)]
  load a Word (T 0) Sp (slot a 1)
  mov a (T 1) (I 2)
  store a Word (T 1) (T 0) 24
  addr a (T 0) "_keel_pool_done_cv"
  cCall p "pthread_cond_broadcast" [R (T 0)]
  jump a loop
  label a wait
  addr a (T 0) "_keel_pool_done_cv"
  addr a (T 1) "_keel_pool_mu"
  cCall p "pthread_cond_wait" [R (T 0), R (T 1)]
  jump a loop
  -- state == 0: unlink our task from _keel_pool_head and run it inline.
  label a stealSelf
  addr a (T 1) "_keel_pool_head" -- prev_ptr = &_keel_pool_head
  label a unlinkLoop
  load a Word (T 2) (T 1) 0 -- cur = *prev_ptr
  branch a Eq (T 2) (R (T 0)) unlinkFound
  mov a (T 1) (R (T 2)) -- prev_ptr = &cur->next (offset 0)
  jump a unlinkLoop
  label a unlinkFound
  load a Word (T 2) (T 0) 0 -- task->next
  store a Word (T 2) (T 1) 0 -- *prev_ptr = task->next
  mov a (T 2) (I 1)
  store a Word (T 2) (T 0) 24 -- state = 1
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_unlock" [R (T 0)]
  load a Word (A 0) Sp (slot a 0)
  call a "_keel_run_task"
  load a Word (T 0) Sp (slot a 0)
  mov a (T 1) (I 2)
  store a Word (T 1) (T 0) 24
  jump a retDone
  label a doneUnlock
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_unlock" [R (T 0)]
  label a retDone
  unframe a 2
  ret a
  where
    loop = local a "jtask_loop"
    wait = local a "jtask_wait"
    stealSelf = local a "jtask_self"
    unlinkLoop = local a "jtask_unlink"
    unlinkFound = local a "jtask_found"
    doneUnlock = local a "jtask_unlock"
    retDone = local a "jtask_ret"

-- | _keel_par: A 0 = f (owned), A 1 = g (owned), A 2 = pairHeader (without count)
-- -> A 0 = freshly allocated pair (f (), g ()).
parFn :: Monad m => Asm m -> ParAsm m -> m ()
parFn a p = do
  fn a "_keel_par"
  -- Slots: 0 = f, 1 = g, 2 = pairHeader, 3 = ra, 4..9 = ParTask (48 bytes)
  frame a 10
  store a Word (A 0) Sp (slot a 0)
  store a Word (A 1) Sp (slot a 1)
  store a Word (A 2) Sp (slot a 2)
  -- Sequential fast path when KEEL_THREADS=1 (0 workers).
  loadSym a (T 0) "_keel_pool_nworkers"
  branch a Eq (T 0) (I 0) seqPath
  -- Mark g (and any shared values captured by both f and g) MT before publishing.
  mov a (A 0) (R (A 1))
  call a "_keel_mark_mt"
  -- Populate stack-allocated ParTask at slot 4.
  op a Add (T 0) Sp (I (toInteger (slot a 4)))
  load a Word (T 1) Sp (slot a 1) -- g
  store a Word (T 1) (T 0) 8 -- arg1 = g
  mov a (T 1) (I 0)
  store a Word (T 1) (T 0) 24 -- state = 0 (queued)
  store a Word (T 1) (T 0) 32 -- extra = 0 (par)
  -- Push task onto pool head.
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_lock" [R (T 0)]
  op a Add (T 0) Sp (I (toInteger (slot a 4)))
  addr a (T 1) "_keel_pool_head"
  load a Word (T 2) (T 1) 0
  store a Word (T 2) (T 0) 0 -- task->next = head
  store a Word (T 0) (T 1) 0 -- head = &task
  addr a (T 0) "_keel_pool_cv"
  cCall p "pthread_cond_signal" [R (T 0)]
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_unlock" [R (T 0)]
  -- Run f () on the current thread.
  load a Word (A 0) Sp (slot a 0)
  mov a (A 1) (I 0)
  load a Word (T 0) (A 0) 0
  callReg a (T 0)
  store a Word (A 0) Sp (slot a 3) -- ra
  -- Join task (runs g inline if still queued, or helps with other work).
  op a Add (A 0) Sp (I (toInteger (slot a 4)))
  call a "_keel_join_task"
  -- Allocate the result pair [ra, task.arg2].
  mov a (A 0) (I 2)
  load a Word (A 1) Sp (slot a 2)
  call a "_keel_alloc"
  load a Word (T 0) Sp (slot a 3) -- ra
  store a Word (T 0) (A 0) 0
  load a Word (T 1) Sp (slot a 6) -- task.arg2 = rb (slot 4 + 16 bytes = slot 6)
  store a Word (T 1) (A 0) 8
  unframe a 10
  ret a
  label a seqPath
  load a Word (A 0) Sp (slot a 0)
  mov a (A 1) (I 0)
  load a Word (T 0) (A 0) 0
  callReg a (T 0)
  store a Word (A 0) Sp (slot a 3) -- ra
  load a Word (A 0) Sp (slot a 1)
  mov a (A 1) (I 0)
  load a Word (T 0) (A 0) 0
  callReg a (T 0)
  store a Word (A 0) Sp (slot a 6) -- rb
  mov a (A 0) (I 2)
  load a Word (A 1) Sp (slot a 2)
  call a "_keel_alloc"
  load a Word (T 0) Sp (slot a 3)
  store a Word (T 0) (A 0) 0
  load a Word (T 1) Sp (slot a 6)
  store a Word (T 1) (A 0) 8
  unframe a 10
  ret a
  where
    seqPath = local a "par_seq"

-- | _keel_par_map: A 0 = f (owned), A 1 = xs (borrowed), A 2 = packed (eInCode | (eOutKind << 4))
-- -> A 0 = fresh Array b.
parMapFn :: Monad m => Asm m -> ParAsm m -> m ()
parMapFn a p = do
  fn a "_keel_par_map"
  -- Slots:
  --  0..4:  MapShared (fn, xs, out, eInCode, eOutKind)
  --  5:     len
  --  6:     k (number of chunks, 1..16)
  --  7:     chunk (len / k)
  --  8:     rem (len - chunk * k, distributed +1 to first rem chunks)
  --  9:     loop index / cur start
  -- 10:     cur offset
  -- 11..100: ParTask[15] (15 * 6 slots = 90 slots)
  frame a 102
  store a Word (A 0) Sp (slot a 0) -- shared.fn = f
  store a Word (A 1) Sp (slot a 1) -- shared.xs = xs
  op a And (T 0) (A 2) (I 0xf)
  store a Word (T 0) Sp (slot a 3) -- shared.eInCode
  op a Shr (T 1) (A 2) (I 4)
  store a Word (T 1) Sp (slot a 4) -- shared.eOutKind
  load a Word (T 2) (A 1) 0 -- len = xs[0]
  store a Word (T 2) Sp (slot a 5)
  -- Allocate output array of capacity = len, length = len.
  mov a (A 0) (R (T 2))
  mov a (A 1) (R (T 1))
  call a "_keel_array_alloc"
  load a Word (T 2) Sp (slot a 5) -- len
  store a Word (T 2) (A 0) 0 -- out.len = len
  store a Word (A 0) Sp (slot a 2) -- shared.out = out
  branch a Eq (T 2) (I 0) doneDropF
  -- Choose chunk count k = min(len, nworkers + 1).
  loadSym a (T 0) "_keel_pool_nworkers"
  op a Add (T 0) (T 0) (I 1) -- total threads (1..16)
  branch a Geu (T 2) (R (T 0)) haveK
  mov a (T 0) (R (T 2))
  label a haveK
  store a Word (T 0) Sp (slot a 6) -- k
  -- If k == 1, run the single slice inline without MT marking or locking!
  mov a (T 1) (I 1)
  branch a Eq (T 0) (R (T 1)) singleChunk
  -- Mark f MT, and xs MT if eInCode == 2 (EPtr).
  load a Word (A 0) Sp (slot a 0)
  call a "_keel_mark_mt"
  load a Word (T 0) Sp (slot a 3)
  mov a (T 1) (I 2)
  branch a Ne (T 0) (R (T 1)) noMarkXs
  load a Word (A 0) Sp (slot a 1)
  call a "_keel_mark_mt"
  label a noMarkXs
  -- Compute chunk = len / k and rem = len - chunk * k.
  load a Word (T 3) Sp (slot a 5) -- len
  load a Word (T 4) Sp (slot a 6) -- k
  divU p (T 5) (T 3) (T 4) -- T 5 = chunk (may clobber T 0..2)
  store a Word (T 5) Sp (slot a 7) -- chunk
  -- rem = len - chunk * k (compute chunk * k by simple loop, k <= 16)
  mov a (T 0) (I 0)
  load a Word (T 1) Sp (slot a 6) -- k
  label a mulLoop
  branch a Eq (T 1) (I 0) mulDone
  op a Add (T 0) (T 0) (R (T 5))
  op a Sub (T 1) (T 1) (I 1)
  jump a mulLoop
  label a mulDone
  load a Word (T 1) Sp (slot a 5) -- len
  op a Sub (T 1) (T 1) (R (T 0)) -- rem = len - chunk * k
  store a Word (T 1) Sp (slot a 8)
  -- Chunk 0 runs on current thread: [0, end0) where end0 = chunk + (rem > 0 ? 1 : 0).
  mov a (T 2) (R (T 5))
  branch a Eq (T 1) (I 0) noRem0
  op a Add (T 2) (T 2) (I 1)
  label a noRem0
  store a Word (T 2) Sp (slot a 10) -- cur = end0 (also end of chunk 0)
  -- Build ParTask[0 .. k-2] for chunks j = 1 .. k-1 and push under pool mutex.
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_lock" [R (T 0)]
  mov a (T 0) (I 1) -- j = 1
  store a Word (T 0) Sp (slot a 9)
  load a Word (T 1) Sp (slot a 10) -- curStart
  -- taskPtr in T 2 = Sp + slot 11
  op a Add (T 2) Sp (I (toInteger (slot a 11)))
  label a pushLoop
  load a Word (T 3) Sp (slot a 6) -- k
  branch a Geu (T 0) (R (T 3)) pushDone
  load a Word (T 3) Sp (slot a 7) -- chunk
  load a Word (T 4) Sp (slot a 8) -- rem
  branch a Geu (T 0) (R (T 4)) noRemJ
  op a Add (T 3) (T 3) (I 1)
  label a noRemJ
  op a Add (T 4) (T 1) (R (T 3)) -- end = curStart + size
  -- Fill ParTask at T 2
  store a Word (T 1) (T 2) 8 -- arg1 = start
  store a Word (T 4) (T 2) 16 -- arg2 = end
  mov a (T 5) (I 0)
  store a Word (T 5) (T 2) 24 -- state = 0 (queued)
  op a Add (T 5) Sp (I (toInteger (slot a 0))) -- &MapShared
  store a Word (T 5) (T 2) 32 -- extra = &MapShared
  -- Push onto _keel_pool_head
  addr a (T 5) "_keel_pool_head"
  load a Word (T 3) (T 5) 0
  store a Word (T 3) (T 2) 0 -- task->next = head
  store a Word (T 2) (T 5) 0 -- head = task
  -- Advance: curStart = end, taskPtr += 48, j += 1
  mov a (T 1) (R (T 4))
  op a Add (T 2) (T 2) (I 48)
  op a Add (T 0) (T 0) (I 1)
  jump a pushLoop
  label a pushDone
  addr a (T 0) "_keel_pool_cv"
  cCall p "pthread_cond_broadcast" [R (T 0)]
  addr a (T 0) "_keel_pool_mu"
  cCall p "pthread_mutex_unlock" [R (T 0)]
  -- Run chunk 0 ([0, end0)) on current thread.
  op a Add (A 0) Sp (I (toInteger (slot a 0)))
  mov a (A 1) (I 0)
  load a Word (A 2) Sp (slot a 10) -- end0
  call a "_keel_par_map_slice"
  -- Join tasks 0 .. k-2.
  mov a (T 0) (I 1)
  store a Word (T 0) Sp (slot a 9) -- j = 1
  op a Add (T 1) Sp (I (toInteger (slot a 11)))
  store a Word (T 1) Sp (slot a 10) -- taskPtr
  label a joinLoop
  load a Word (T 0) Sp (slot a 9)
  load a Word (T 1) Sp (slot a 6) -- k
  branch a Geu (T 0) (R (T 1)) doneDropF
  load a Word (A 0) Sp (slot a 10)
  call a "_keel_join_task"
  load a Word (T 0) Sp (slot a 9)
  op a Add (T 0) (T 0) (I 1)
  store a Word (T 0) Sp (slot a 9)
  load a Word (T 1) Sp (slot a 10)
  op a Add (T 1) (T 1) (I 48)
  store a Word (T 1) Sp (slot a 10)
  jump a joinLoop
  label a singleChunk
  op a Add (A 0) Sp (I (toInteger (slot a 0)))
  mov a (A 1) (I 0)
  load a Word (A 2) Sp (slot a 5) -- len
  call a "_keel_par_map_slice"
  label a doneDropF
  load a Word (A 0) Sp (slot a 0) -- f
  call a "_keel_drop"
  load a Word (A 0) Sp (slot a 2) -- out
  unframe a 102
  ret a
  where
    haveK = local a "pmap_k"
    singleChunk = local a "pmap_single"
    noMarkXs = local a "pmap_nomark"
    mulLoop = local a "pmap_mul"
    mulDone = local a "pmap_mul_done"
    noRem0 = local a "pmap_norem0"
    pushLoop = local a "pmap_push"
    noRemJ = local a "pmap_noremj"
    pushDone = local a "pmap_push_done"
    joinLoop = local a "pmap_join"
    doneDropF = local a "pmap_done"

-- | _keel_par_map_slice: A 0 = MapShared*, A 1 = start, A 2 = end.
parMapSlice :: Monad m => Asm m -> m ()
parMapSlice a = do
  fn a "_keel_par_map_slice"
  frame a 3 -- slot 0: shared, slot 1: idx, slot 2: end
  store a Word (A 0) Sp (slot a 0)
  store a Word (A 1) Sp (slot a 1)
  store a Word (A 2) Sp (slot a 2)
  label a loop
  load a Word (T 0) Sp (slot a 1) -- idx
  load a Word (T 1) Sp (slot a 2) -- end
  branch a Geu (T 0) (R (T 1)) done
  load a Word (T 2) Sp (slot a 0) -- shared
  -- Load and dup closure f (caller owns 1 ref across all slices; each call consumes 1).
  load a Word (A 0) (T 2) 0 -- f
  incRef a (A 0) (T 3) (T 4) (T 5)
  -- Load xs[idx] into A 1 according to eInCode.
  load a Word (T 3) (T 2) 8 -- xs
  load a Word (T 4) (T 2) 24 -- eInCode
  branch a Eq (T 4) (I 0) inU32
  mov a (T 5) (I 4)
  branch a Eq (T 4) (R (T 5)) inI32
  mov a (T 5) (I 3)
  branch a Eq (T 4) (R (T 5)) inU8
  mov a (T 5) (I 7)
  branch a Eq (T 4) (R (T 5)) inI8
  -- Word (1) or Ptr (2): 8-byte load.
  addScaled a (T 5) (T 3) (T 0) 3
  load a Word (A 1) (T 5) 16
  mov a (T 5) (I 2)
  branch a Ne (T 4) (R (T 5)) callF
  incRef a (A 1) (T 3) (T 4) (T 5)
  jump a callF
  label a inU32
  addScaled a (T 5) (T 3) (T 0) 2
  load a (Half32 False) (A 1) (T 5) 16
  jump a callF
  label a inI32
  addScaled a (T 5) (T 3) (T 0) 2
  load a (Half32 True) (A 1) (T 5) 16
  jump a callF
  label a inU8
  op a Add (T 5) (T 3) (R (T 0))
  load a Byte (A 1) (T 5) 16
  jump a callF
  label a inI8
  op a Add (T 5) (T 3) (R (T 0))
  load a Byte (A 1) (T 5) 16
  op a Shl (A 1) (A 1) (I 56)
  op a Sar (A 1) (A 1) (I 56)
  label a callF
  load a Word (T 0) (A 0) 0 -- closure code ptr
  callReg a (T 0) -- A 0 = f(elem)
  -- Store result A 0 into out[idx] according to eOutKind.
  load a Word (T 0) Sp (slot a 1) -- idx
  load a Word (T 2) Sp (slot a 0) -- shared
  load a Word (T 3) (T 2) 16 -- out
  load a Word (T 4) (T 2) 32 -- eOutKind
  branch a Eq (T 4) (I 0) out4
  mov a (T 5) (I 3)
  branch a Eq (T 4) (R (T 5)) out1
  addScaled a (T 5) (T 3) (T 0) 3
  store a Word (A 0) (T 5) 16
  jump a next
  label a out4
  addScaled a (T 5) (T 3) (T 0) 2
  store a (Half32 False) (A 0) (T 5) 16
  jump a next
  label a out1
  op a Add (T 5) (T 3) (R (T 0))
  store a Byte (A 0) (T 5) 16
  label a next
  op a Add (T 0) (T 0) (I 1)
  store a Word (T 0) Sp (slot a 1)
  jump a loop
  label a done
  unframe a 3
  ret a
  where
    loop = local a "pms_loop"
    inU32 = local a "pms_u32"
    inI32 = local a "pms_i32"
    inU8 = local a "pms_u8"
    inI8 = local a "pms_i8"
    callF = local a "pms_call"
    out4 = local a "pms_out4"
    out1 = local a "pms_out1"
    next = local a "pms_next"
    done = local a "pms_done"

-- Phase 2: OS threads (Handle a) and linear channels (Tx a, Rx a) -------------------------
--
-- Handle struct (ctxSize + 32 = 784 bytes, calloc'd, freed on threadJoin):
--   0..(ctxSize-1): KeelCtx (arena_base = -1, fl = h + 80)
--  ctxSize:         pthread_t tid
--  ctxSize + 8:     closure ptr (owned, MT)
--  ctxSize + 16:    result word
--
-- Chan struct (176 bytes, calloc'd, freed on chanRecv returning None):
--    0..63: pthread_mutex_t
--  64..127: pthread_cond_t
--      128: int64_t* buf (ring buffer, cap is a power of 2, starts 16)
--      136: cap
--      144: head
--      152: count
--      160: closed (0 or 1)

-- | _keel_spawn: A 0 = closure (owned) -> A 0 = Handle*
spawnFn :: Monad m => Asm m -> ParAsm m -> m ()
spawnFn a p = do
  fn a "_keel_spawn"
  frame a 10 -- slot 0: closure, slot 1: handle, slots 2..9: pthread_attr_t (64 bytes)
  store a Word (A 0) Sp (slot a 0)
  call a "_keel_mark_mt"
  cCall p "calloc" [I 1, I (ctxSize + 32)]
  branch a Eq (A 0) (I 0) "_keel_panic_oom"
  store a Word (A 0) Sp (slot a 1)
  mov a (T 0) (I (-1))
  store a Word (T 0) (A 0) 16 -- ctx.arena_base = -1
  op a Add (T 0) (A 0) (I 80)
  store a Word (T 0) (A 0) 32 -- ctx.fl = &ctx.freelists[0]
  load a Word (T 1) Sp (slot a 0) -- closure
  store a Word (T 1) (A 0) (fromInteger (ctxSize + 8)) -- h->clo
  -- Configure an 8 MiB stack for spawned OS threads.
  op a Add (T 0) Sp (I (toInteger (slot a 2)))
  cCall p "pthread_attr_init" [R (T 0)]
  op a Add (T 0) Sp (I (toInteger (slot a 2)))
  cCall p "pthread_attr_setstacksize" [R (T 0), I (8 * 1024 * 1024)]
  load a Word (A 0) Sp (slot a 1) -- handle
  op a Add (T 2) (A 0) (I ctxSize) -- &h->tid
  op a Add (T 1) Sp (I (toInteger (slot a 2))) -- &attr
  addr a (T 3) "_keel_spawn_entry"
  cCall p "pthread_create" [R (T 2), R (T 1), R (T 3), R (A 0)]
  op a Add (T 0) Sp (I (toInteger (slot a 2)))
  cCall p "pthread_attr_destroy" [R (T 0)]
  load a Word (A 0) Sp (slot a 1)
  unframe a 10
  ret a

-- | _keel_spawn_body: run by _keel_spawn_entry with ctxReg = Handle*.
spawnBody :: Monad m => Asm m -> m ()
spawnBody a = do
  fn a "_keel_spawn_body"
  frame a 0
  rtAddr a RtHeapPtr (T 0) -- Handle* == KeelCtx*
  load a Word (A 0) (T 0) (fromInteger (ctxSize + 8)) -- closure
  mov a (A 1) (I 0) -- UnitLit
  load a Word (T 1) (A 0) 0 -- code ptr
  callReg a (T 1) -- result in A 0
  rtAddr a RtHeapPtr (T 0)
  store a Word (A 0) (T 0) (fromInteger (ctxSize + 16)) -- h->res = result
  call a "_keel_merge_stats"
  unframe a 0
  ret a

-- | _keel_join: A 0 = Handle* -> A 0 = result word (owned).
joinFn :: Monad m => Asm m -> ParAsm m -> m ()
joinFn a p = do
  fn a "_keel_join"
  frame a 2 -- slot 0: handle, slot 1: result
  store a Word (A 0) Sp (slot a 0)
  load a Word (T 0) (A 0) (fromInteger ctxSize) -- tid
  cCall p "pthread_join" [R (T 0), I 0]
  load a Word (T 0) Sp (slot a 0)
  load a Word (T 1) (T 0) (fromInteger (ctxSize + 16)) -- res
  store a Word (T 1) Sp (slot a 1)
  cCall p "free" [R (T 0)]
  load a Word (A 0) Sp (slot a 1)
  unframe a 2
  ret a

-- | _keel_chan_new: A 0 = pair template (for (Tx a, Rx a)) -> A 0 = pair [ch, ch].
chanNewFn :: Monad m => Asm m -> ParAsm m -> m ()
chanNewFn a p = do
  fn a "_keel_chan_new"
  frame a 2 -- slot 0: pairTmpl, slot 1: ch
  store a Word (A 0) Sp (slot a 0)
  cCall p "calloc" [I 1, I 176]
  branch a Eq (A 0) (I 0) "_keel_panic_oom"
  store a Word (A 0) Sp (slot a 1)
  cCall p "pthread_mutex_init" [R (A 0), I 0]
  load a Word (T 0) Sp (slot a 1)
  op a Add (T 0) (T 0) (I 64)
  cCall p "pthread_cond_init" [R (T 0), I 0]
  cCall p "malloc" [I (16 * 8)]
  branch a Eq (A 0) (I 0) "_keel_panic_oom"
  load a Word (T 0) Sp (slot a 1)
  store a Word (A 0) (T 0) 128 -- ch->buf
  mov a (T 1) (I 16)
  store a Word (T 1) (T 0) 136 -- ch->cap = 16
  mov a (A 0) (I 2)
  load a Word (A 1) Sp (slot a 0)
  call a "_keel_alloc"
  load a Word (T 0) Sp (slot a 1)
  store a Word (T 0) (A 0) 0 -- tx
  store a Word (T 0) (A 0) 8 -- rx
  unframe a 2
  ret a

-- | _keel_chan_send: A 0 = tx (Chan*), A 1 = val (owned), A 2 = valIsPtr -> A 0 = tx.
chanSendFn :: Monad m => Asm m -> ParAsm m -> m ()
chanSendFn a p = do
  fn a "_keel_chan_send"
  frame a 4 -- slot 0: ch, slot 1: val, slot 2: newCap, slot 3: newBuf
  store a Word (A 0) Sp (slot a 0)
  store a Word (A 1) Sp (slot a 1)
  branch a Eq (A 2) (I 0) noMark
  mov a (A 0) (R (A 1))
  call a "_keel_mark_mt"
  label a noMark
  load a Word (T 0) Sp (slot a 0)
  cCall p "pthread_mutex_lock" [R (T 0)]
  load a Word (T 0) Sp (slot a 0)
  load a Word (T 1) (T 0) 136 -- cap
  load a Word (T 2) (T 0) 152 -- count
  branch a Ltu (T 2) (R (T 1)) hasRoom
  -- Grow ring buffer: newCap = cap * 2.
  op a Shl (T 3) (T 1) (I 1)
  store a Word (T 3) Sp (slot a 2)
  op a Shl (T 4) (T 3) (I 3) -- bytes = newCap * 8
  cCall p "malloc" [R (T 4)]
  branch a Eq (A 0) (I 0) "_keel_panic_oom"
  store a Word (A 0) Sp (slot a 3) -- newBuf
  load a Word (T 0) Sp (slot a 0) -- ch
  load a Word (T 1) (T 0) 128 -- oldBuf
  load a Word (T 2) (T 0) 136 -- oldCap
  op a Sub (T 2) (T 2) (I 1) -- mask = oldCap - 1
  load a Word (T 3) (T 0) 144 -- head
  load a Word (T 4) (T 0) 152 -- count
  mov a (T 5) (I 0) -- j = 0
  label a copyLoop
  branch a Geu (T 5) (R (T 4)) copyDone
  op a Add (A 1) (T 3) (R (T 5))
  op a And (A 1) (A 1) (R (T 2)) -- srcIdx = (head + j) & mask
  loadIx a (A 2) (T 1) (A 1) 3
  storeIx a (A 2) (A 0) (T 5) 3 (A 1)
  op a Add (T 5) (T 5) (I 1)
  jump a copyLoop
  label a copyDone
  cCall p "free" [R (T 1)] -- free oldBuf
  load a Word (T 0) Sp (slot a 0)
  load a Word (T 1) Sp (slot a 3) -- newBuf
  load a Word (T 2) Sp (slot a 2) -- newCap
  store a Word (T 1) (T 0) 128 -- ch->buf = newBuf
  store a Word (T 2) (T 0) 136 -- ch->cap = newCap
  mov a (T 3) (I 0)
  store a Word (T 3) (T 0) 144 -- ch->head = 0
  label a hasRoom
  load a Word (T 0) Sp (slot a 0) -- ch
  load a Word (T 1) (T 0) 128 -- buf
  load a Word (T 2) (T 0) 136 -- cap
  op a Sub (T 2) (T 2) (I 1) -- mask
  load a Word (T 3) (T 0) 144 -- head
  load a Word (T 4) (T 0) 152 -- count
  op a Add (T 3) (T 3) (R (T 4))
  op a And (T 3) (T 3) (R (T 2)) -- idx = (head + count) & mask
  load a Word (T 5) Sp (slot a 1) -- val
  storeIx a (T 5) (T 1) (T 3) 3 (T 2)
  op a Add (T 4) (T 4) (I 1)
  store a Word (T 4) (T 0) 152 -- count++
  op a Add (T 1) (T 0) (I 64)
  cCall p "pthread_cond_signal" [R (T 1)]
  load a Word (T 0) Sp (slot a 0)
  cCall p "pthread_mutex_unlock" [R (T 0)]
  load a Word (A 0) Sp (slot a 0) -- return tx
  unframe a 4
  ret a
  where
    noMark = local a "csend_nomark"
    copyLoop = local a "csend_copy"
    copyDone = local a "csend_copied"
    hasRoom = local a "csend_room"

-- | _keel_chan_close: A 0 = tx (Chan*) -> A 0 = 0 (Unit).
chanCloseFn :: Monad m => Asm m -> ParAsm m -> m ()
chanCloseFn a p = do
  fn a "_keel_chan_close"
  frame a 1
  store a Word (A 0) Sp (slot a 0)
  cCall p "pthread_mutex_lock" [R (A 0)]
  load a Word (T 0) Sp (slot a 0)
  mov a (T 1) (I 1)
  store a Word (T 1) (T 0) 160 -- ch->closed = 1
  op a Add (T 1) (T 0) (I 64)
  cCall p "pthread_cond_broadcast" [R (T 1)]
  load a Word (T 0) Sp (slot a 0)
  cCall p "pthread_mutex_unlock" [R (T 0)]
  mov a (A 0) (I 0)
  unframe a 1
  ret a

-- | _keel_chan_recv: A 0 = rx (Chan*), A 1 = noneTmpl, A 2 = someTmpl, T 4 = pairTmpl
-- -> A 0 = Option (a, Rx a).
chanRecvFn :: Monad m => Asm m -> ParAsm m -> m ()
chanRecvFn a p = do
  fn a "_keel_chan_recv"
  frame a 5 -- slot 0: rx, 1: noneTmpl, 2: someTmpl, 3: pairTmpl, 4: val / pair
  store a Word (A 0) Sp (slot a 0)
  store a Word (A 1) Sp (slot a 1)
  store a Word (A 2) Sp (slot a 2)
  store a Word (T 4) Sp (slot a 3)
  cCall p "pthread_mutex_lock" [R (A 0)]
  label a loop
  load a Word (T 0) Sp (slot a 0) -- ch
  load a Word (T 1) (T 0) 152 -- count
  branch a Ne (T 1) (I 0) gotOne
  load a Word (T 2) (T 0) 160 -- closed
  branch a Ne (T 2) (I 0) closedEmpty
  op a Add (T 1) (T 0) (I 64) -- cond
  cCall p "pthread_cond_wait" [R (T 1), R (T 0)]
  jump a loop
  label a gotOne
  load a Word (T 2) (T 0) 128 -- buf
  load a Word (T 3) (T 0) 144 -- head
  loadIx a (T 4) (T 2) (T 3) 3 -- val = buf[head]
  store a Word (T 4) Sp (slot a 4)
  load a Word (T 5) (T 0) 136 -- cap
  op a Sub (T 5) (T 5) (I 1) -- mask
  op a Add (T 3) (T 3) (I 1)
  op a And (T 3) (T 3) (R (T 5))
  store a Word (T 3) (T 0) 144 -- head = (head + 1) & mask
  op a Sub (T 1) (T 1) (I 1)
  store a Word (T 1) (T 0) 152 -- count--
  cCall p "pthread_mutex_unlock" [R (T 0)]
  -- Allocate Pair(val, rx), then Some(pair).
  mov a (A 0) (I 2)
  load a Word (A 1) Sp (slot a 3) -- pairTmpl
  call a "_keel_alloc"
  load a Word (T 0) Sp (slot a 4) -- val
  store a Word (T 0) (A 0) 0
  load a Word (T 1) Sp (slot a 0) -- rx
  store a Word (T 1) (A 0) 8
  store a Word (A 0) Sp (slot a 4) -- pair
  mov a (A 0) (I 1)
  load a Word (A 1) Sp (slot a 2) -- someTmpl
  call a "_keel_alloc"
  load a Word (T 0) Sp (slot a 4) -- pair
  store a Word (T 0) (A 0) 0
  unframe a 5
  ret a
  label a closedEmpty
  cCall p "pthread_mutex_unlock" [R (T 0)]
  load a Word (T 0) Sp (slot a 0)
  cCall p "pthread_mutex_destroy" [R (T 0)]
  load a Word (T 0) Sp (slot a 0)
  op a Add (T 1) (T 0) (I 64)
  cCall p "pthread_cond_destroy" [R (T 1)]
  load a Word (T 0) Sp (slot a 0)
  load a Word (T 1) (T 0) 128 -- buf
  cCall p "free" [R (T 1)]
  load a Word (T 0) Sp (slot a 0)
  cCall p "free" [R (T 0)]
  mov a (A 0) (I 0)
  load a Word (A 1) Sp (slot a 1) -- noneTmpl
  call a "_keel_alloc"
  unframe a 5
  ret a
  where
    loop = local a "crecv_loop"
    gotOne = local a "crecv_got"
    closedEmpty = local a "crecv_closed"
