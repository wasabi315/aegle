-- | Periodic progress and resource reports for @aegle index@.
module Aegle.Cli.Heartbeat
  ( Snapshot (..),
    initialSnapshot,
    applyEvent,
    Resources (..),
    readResources,
    renderHeartbeat,
    withHeartbeat,
  )
where

import Aegle.Index (Event (..), Reporter, Step (..), renderPhase)
import Aegle.Prelude
import Control.Concurrent
import Control.Exception (IOException, bracket, catch)
import Data.IORef
import Data.Text qualified as T
import Data.Text.IO qualified as T
import GHC.Clock (getMonotonicTime)
import GHC.Stats
import Numeric (showFFloat)

-- | Progress accumulated from indexer events.
data Snapshot = Snapshot
  { current :: Maybe (Event, Double),
    modulesDone :: Int,
    definitions :: Int
  }

initialSnapshot :: Snapshot
initialSnapshot = Snapshot Nothing 0 0

applyEvent :: Double -> Event -> Snapshot -> Snapshot
applyEvent now ev s = case ev.step of
  ModuleStarted {} -> s {current = Just (ev, now)}
  ModuleFinished {} -> s {current = Nothing, modulesDone = s.modulesDone + 1}
  DefinitionTranslated {} -> s {definitions = s.definitions + 1}
  _ -> s

data Resources = Resources
  { rssKiB :: Maybe Int,
    peakRssKiB :: Maybe Int,
    rts :: Maybe RTSStats
  }

-- | Read the resident set size from @/proc/self/status@ (Linux) and GHC's
-- runtime statistics (requires @+RTS -T@).
readResources :: IO Resources
readResources = do
  status <- T.readFile "/proc/self/status" `catch` \(_ :: IOException) -> pure ""
  let field name =
        listToMaybe
          [ n
          | l <- T.lines status,
            Just rest <- [T.stripPrefix (name <> ":") l],
            (w : _) <- [T.words rest],
            Just n <- [readMaybe (T.unpack w)]
          ]
  rts <- getRTSStatsEnabled >>= \case
    True -> Just <$> getRTSStats
    False -> pure Nothing
  pure Resources {rssKiB = field "VmRSS", peakRssKiB = field "VmHWM", rts}

-- | Render elapsed time, throughput, the module in progress and resources.
renderHeartbeat :: Double -> Double -> Snapshot -> Resources -> T.Text
renderHeartbeat elapsed now Snapshot {..} Resources {..} =
  T.intercalate " | " $
    [ "heartbeat " <> secs elapsed,
      "modules " <> tshow modulesDone <> " (" <> rate modulesDone <> "/s)",
      "definitions " <> tshow definitions <> " (" <> rate definitions <> "/s)"
    ]
      ++ [ "current " <> renderCurrent ev <> " for " <> secs (now - t)
         | Just (ev, t) <- [current]
         ]
      ++ [ "RSS " <> kib r <> " (peak " <> maybe "?" kib peakRssKiB <> ")"
         | Just r <- [rssKiB]
         ]
      ++ [ "heap live "
             <> bytes s.gc.gcdetails_live_bytes
             <> " (max "
             <> bytes s.max_live_bytes
             <> "), GCs "
             <> tshow s.gcs
             <> " (major "
             <> tshow s.major_gcs
             <> "), GC CPU "
             <> secs (fromIntegral s.gc_cpu_ns / 1e9 :: Double)
         | Just s <- [rts]
         ]
  where
    rate n = T.pack $ showFFloat (Just 1) (fromIntegral n / max 1e-3 elapsed :: Double) ""
    secs s = T.pack $ showFFloat (Just 1) s "s"
    kib k = gib (fromIntegral k * 1024)
    bytes b = gib (fromIntegral b)
    gib :: Double -> T.Text
    gib b = T.pack $ showFFloat (Just 2) (b / 2 ^ (30 :: Int)) " GiB"
    renderCurrent ev = case ev.step of
      ModuleStarted i n path ->
        ev.library <> " " <> renderPhase ev.phase <> " " <> tshow i <> "/" <> tshow n <> " " <> T.pack path
      _ -> ""
    tshow :: (Show a) => a -> T.Text
    tshow = T.pack . show

-- | Run an action with a reporter that feeds a heartbeat thread. The thread
-- reports every @interval@ seconds; an interval of 0 disables it.
withHeartbeat :: Double -> (T.Text -> IO ()) -> (Reporter -> IO r) -> IO r
withHeartbeat interval emit act = do
  start <- getMonotonicTime
  ref <- newIORef initialSnapshot
  let reporter ev = do
        now <- getMonotonicTime
        atomicModifyIORef' ref \s -> (applyEvent now ev s, ())
      beat = forever do
        threadDelay (round (interval * 1e6))
        now <- getMonotonicTime
        snapshot <- readIORef ref
        resources <- readResources
        emit $ renderHeartbeat (now - start) now snapshot resources
  if interval <= 0
    then act reporter
    else bracket (forkIO beat) killThread \_ -> act reporter
