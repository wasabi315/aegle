-- | Log files written by @aegle index@.
module Aegle.Cli.LogFiles
  ( Logger,
    withIndexLogger,
  )
where

import Aegle.Prelude
import Control.Concurrent.MVar
import Control.Exception (finally)
import Data.Map.Strict qualified as M
import Data.Text qualified as T
import Data.Time
import Prettyprinter
import Prettyprinter.Render.Terminal qualified as Terminal
import Prettyprinter.Render.Text qualified as Text
import System.Directory
import System.FilePath
import System.IO

type Logger = "logName" :? T.Text -> Doc Terminal.AnsiStyle -> IO ()

-- | Logs created at startup, so that @tail -f@ works immediately.
initialLogs :: [T.Text]
initialLogs = ["progress", "transp"]

-- | Run an action with a logger. A named log @NAME@ goes to
-- @.aegle-log/NAME.log@; unnamed messages go to stderr.
--
-- Index logs of the previous run are first moved to
-- @.aegle-log/previous/TIMESTAMP@. Log files stay open for the whole run and
-- one lock serialises writes from all threads.
withIndexLogger :: (Logger -> IO r) -> IO r
withIndexLogger act = do
  logDir <- (</> ".aegle-log") <$> getCurrentDirectory
  createDirectoryIfMissing True logDir
  archivePreviousLogs logDir
  lock <- newMVar M.empty
  let openLog hdls name = case M.lookup name hdls of
        Just hdl -> pure (hdls, hdl)
        Nothing -> do
          let file = logDir </> T.unpack name <.> "log"
          createDirectoryIfMissing True (takeDirectory file)
          hdl <- openFile file WriteMode
          hSetBuffering hdl LineBuffering
          hSetEncoding hdl utf8
          pure (M.insert name hdl hdls, hdl)
      logger :: Logger
      logger (ArgF logName) msg = modifyMVar_ lock \hdls -> case logName of
        Nothing -> hdls <$ Terminal.hPutDoc stderr (msg <> line)
        Just name -> do
          (hdls, hdl) <- openLog hdls name
          hdls <$ Text.hPutDoc hdl (unAnnotate msg <> line)
  modifyMVar_ lock \hdls -> foldM (\hdls name -> fst <$> openLog hdls name) hdls initialLogs
  for_ initialLogs \name ->
    hPutStrLn stderr $ "Log: " <> logDir </> T.unpack name <.> "log"
  act logger `finally` (readMVar lock >>= traverse_ hClose)

-- | Move everything except search logs and older archives to
-- @previous/TIMESTAMP@.
archivePreviousLogs :: FilePath -> IO ()
archivePreviousLogs logDir = do
  entries <- filter (`notElem` ["previous", "search"]) <$> listDirectory logDir
  unless (null entries) do
    stamp <- formatTime defaultTimeLocale "%Y%m%dT%H%M%S" <$> getZonedTime
    let dest = logDir </> "previous" </> stamp
    createDirectoryIfMissing True dest
    for_ entries \entry -> renamePath (logDir </> entry) (dest </> entry)
    hPutStrLn stderr $ "Previous logs: " <> dest
