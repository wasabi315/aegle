-- | Progress events emitted by the indexer.
module Aegle.Index.Progress
  ( Phase (..),
    Event (..),
    Step (..),
    Reporter,
    silentReporter,
    renderPhase,
    renderEvent,
  )
where

import Aegle.Prelude
import Data.Text qualified as T
import Numeric (showFFloat)

-- | Each library is traversed twice.
data Phase
  = -- | Load interfaces, decide transparency and record module origins.
    Collect
  | -- | Translate definitions and pass them to the database builder.
    Translate
  deriving stock (Eq, Ord, Show, Generic)

data Event = Event
  { library :: T.Text,
    phase :: Phase,
    step :: Step
  }
  deriving stock (Eq, Show, Generic)

data Step
  = -- | Number of source files.
    LibraryStarted Int
  | -- | 1-based position, number of source files, source file.
    ModuleStarted Int Int FilePath
  | -- | 1-based position, number of source files, source file, seconds.
    ModuleFinished Int Int FilePath Double
  | -- | Qualified name, seconds. Emitted in the 'Translate' phase only.
    DefinitionTranslated T.Text Double
  | -- | Number of source files, seconds.
    LibraryFinished Int Double
  deriving stock (Eq, Show, Generic)

type Reporter = Event -> IO ()

silentReporter :: Reporter
silentReporter _ = pure ()

renderPhase :: Phase -> T.Text
renderPhase = \case
  Collect -> "collect"
  Translate -> "translate"

renderEvent :: Event -> T.Text
renderEvent Event {..} =
  T.unwords $ library : renderPhase phase : case step of
    LibraryStarted n -> ["start", count n "files"]
    ModuleStarted i n path -> ["start", position i n, T.pack path]
    ModuleFinished i n path secs -> ["done", position i n, T.pack path, seconds secs]
    DefinitionTranslated name secs -> ["definition", name, seconds secs]
    LibraryFinished n secs -> ["done", count n "files", seconds secs]
  where
    position i n = T.pack (show i) <> "/" <> T.pack (show n)
    count n what = T.pack (show n) <> " " <> what
    seconds s = T.pack (showFFloat (Just 3) s "s")
