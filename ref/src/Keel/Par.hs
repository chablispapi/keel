-- | Lightweight deterministic parallel map over lists using only @base@'s threaded RTS.
-- When running with a single capability (@-N1@) or on small inputs, executes sequentially.
module Keel.Par (parMapChunks) where

import Control.Concurrent (forkIO, getNumCapabilities, newEmptyMVar, putMVar, takeMVar)
import Control.Exception (SomeException, evaluate, try)
import Control.Monad (forM, forM_)
import System.IO.Unsafe (unsafePerformIO)

-- | Apply @f@ to every element of @xs@ in parallel chunks, forcing each result element to
-- normal form via @nf@ on its worker thread. Order is preserved deterministically.
parMapChunks :: (b -> ()) -> (a -> b) -> [a] -> [b]
parMapChunks nf f xs
  | null xs = []
  | otherwise = unsafePerformIO $ do
      caps <- getNumCapabilities
      let n = length xs
      if caps <= 1 || n < 16
        then pure (map f xs)
        else do
          let k = min caps n
              chunkSize = (n + k - 1) `div` k
              chunks = splitEvery chunkSize xs
          mvars <- forM chunks $ \chunk -> do
            mv <- newEmptyMVar
            _ <- forkIO $ do
              res <- try @SomeException $ do
                let ys = map f chunk
                forM_ ys (\y -> evaluate (nf y))
                pure ys
              putMVar mv res
            pure mv
          results <- mapM takeMVar mvars
          concat <$> mapM (either (error . show) pure) results
{-# NOINLINE parMapChunks #-}

splitEvery :: Int -> [a] -> [[a]]
splitEvery _ [] = []
splitEvery k ys = let (a, b) = splitAt k ys in a : splitEvery k b
