module Aegle.Cli.Index
  ( index,
    Command (..),
  )
where

import Aegle.Cli.Heartbeat
import Aegle.Cli.LogFiles
import Aegle.Database.Backend.PostgreSQL
import Aegle.Index qualified as Index
import Aegle.Index.Statistics
import Aegle.Prelude
import Control.Exception
import Control.Foldl qualified as Foldl
import Data.Aeson as JSON
import Data.Set qualified as S
import Data.Text qualified as T
import Data.Vector qualified as V
import Data.Yaml as Yaml
import GHC.Clock (getMonotonicTime)
import Numeric (showFFloat)
import Deriving.Aeson
import Hasql.Connection
import Hasql.Connection.Setting
import Prettyprinter
import Prettyprinter.Render.Terminal
import System.Directory
import System.Exit
import System.FilePath

--------------------------------------------------------------------------------
-- Options

data Command = Command
  { connSetting :: Setting,
    configFile :: FilePath,
    enableStatistics :: Bool,
    heartbeat :: Double,
    logDefinitionTimes :: Bool
  }

--------------------------------------------------------------------------------

index :: Command -> IO ()
index Command {..} = do
  config <- loadConfigFile configFile
  withIndexLogger \logger -> do
    logReporter <- progressReporter logger logDefinitionTimes
    let emitHeartbeat msg = do
          logger ! #logName "progress" $ pretty msg
          logger ! defaults $ pretty msg
    withHeartbeat heartbeat emitHeartbeat \heartbeatReporter -> do
      let reporter event = logReporter event *> heartbeatReporter event
      logger ! #logName "progress" $ "Aegle embeds Agda" <+> pretty Index.agdaVersion
      let statsBuilder =
            if enableStatistics
              then Just <$> Foldl.generalize statisticsBuilder
              else pure Nothing
          logFailure (failure :: Index.IndexFailure) = do
            logger ! #logName "progress" $ pretty (displayException failure)
            throwIO failure

      (health, stats) <- handle logFailure $ withConnect connSetting \conn -> do
        migrate conn
        Index.index config logger reporter do
          liftA2 (,) (newDbBuilder conn) statsBuilder

      logHealth logger health
      traverse_ (JSON.encodeFile "stats.json") stats

-- | Write every event to @progress.log@, prefixed with the elapsed time, and
-- library boundaries to stderr. Definition timings go to @definitions.log@
-- only if requested.
progressReporter :: Logger -> Bool -> IO Index.Reporter
progressReporter logger logDefinitionTimes = do
  start <- getMonotonicTime
  pure \event -> do
    now <- getMonotonicTime
    let msg =
          brackets (pretty (showFFloat (Just 3) (now - start) "s"))
            <+> pretty (Index.renderEvent event)
    case event.step of
      Index.DefinitionTranslated {}
        | logDefinitionTimes -> logger ! #logName "definitions" $ msg
        | otherwise -> pure ()
      Index.LibraryStarted {} -> do
        logger ! #logName "progress" $ msg
        logger ! defaults $ msg
      Index.LibraryFinished {} -> do
        logger ! #logName "progress" $ msg
        logger ! defaults $ msg
      _ -> logger ! #logName "progress" $ msg

--------------------------------------------------------------------------------
-- Load config

newtype RawConfig = RawConfig
  { libraries :: [RawLibraryConfig]
  }
  deriving stock (Generic)
  deriving (FromJSON) via Generically RawConfig

data RawLibraryConfig = RawLibraryConfig
  { path :: FilePath,
    transparentDefs :: TransparentDefMode,
    except :: Maybe (S.Set T.Text)
  }
  deriving stock (Generic)
  deriving
    (FromJSON)
    via CustomJSON '[FieldLabelModifier '[CamelToSnake]] RawLibraryConfig

data TransparentDefMode
  = None
  | Auto
  deriving stock (Generic)
  deriving
    (FromJSON)
    via CustomJSON '[ConstructorTagModifier '[CamelToSnake]] TransparentDefMode

loadConfigFile :: FilePath -> IO Index.Config
loadConfigFile configFile = do
  configFile' <- makeAbsolute configFile
  let configDir = takeDirectory configFile'
  rawConfig <- Yaml.decodeFileThrow @_ @RawConfig configFile'
  let libraryConfigs =
        rawConfig.libraries <&> \config -> do
          let path = resolvePath configDir config.path
              transparentDefPolicy = case (config.transparentDefs, config.except) of
                (None, _) -> Index.None
                (Auto, exc) -> Index.AllExcept $ fold exc
          Index.LibraryConfig {..}
  pure Index.Config {..}

resolvePath :: FilePath -> FilePath -> FilePath
resolvePath base path
  | isAbsolute path = normalise path
  | otherwise = normalise $ base </> path

--------------------------------------------------------------------------------
-- Log

logHealth :: Logger -> HealthCheck -> IO ()
logHealth logger HealthCheck {..} = do
  let danglingExportsOk = V.null danglingExports
  unless danglingExportsOk do
    logger ! defaults $ danglingExportsDoc danglingExports

  let healthy = danglingExportsOk
  when healthy do
    logger ! defaults $ annotate (color Green) "No problem found in DB"
  where
    danglingExportsDoc danglingExports =
      vsep
        $ ( annotate (color Yellow) do
              "WARNING: Dangling exports found (Total" <+> pretty (V.length danglingExports) <> ")"
          )
        : [ "・" <+> pretty exportAsQual <+> "→" <+> pretty canonicalName
          | DanglingExport {..} <- V.toList danglingExports
          ]

--------------------------------------------------------------------------------

orDie :: IO (Either String a) -> IO a
orDie m = m >>= either die pure

withConnect :: Setting -> (Connection -> IO r) -> IO r
withConnect connSetting =
  bracket (orDie $ first show <$> acquire [connSetting]) release
