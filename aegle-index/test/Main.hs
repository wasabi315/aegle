module Main (main) where

import Aegle.Prelude
import Aegle.Core.Name qualified as TS
import Aegle.Database.Backend qualified as DB
import Aegle.Index qualified as Index
import Control.Foldl qualified as Foldl
import Data.IORef
import Data.Set qualified as S
import Paths_aegle_index (getDataFileName)
import Test.Tasty
import Test.Tasty.HUnit

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests = testGroup "Aegle.Index"
  [ testCase "reexports refer to indexed definitions" do
      fixture <- getDataFileName "test/fixtures/reexports"
      fragments <-
        Index.index (config fixture) silentLogger Index.silentReporter (Foldl.generalize Foldl.list)

      let definitions = allDefinitions fragments
          exports = exportsFrom "Reexports" fragments
          indexedNames = S.fromList $ map (.name) definitions
          exportedNames = map (.exportAs.name) exports

      -- ordinary reexports survive
      assertBool "zero should be exported" $ "zero" `elem` exportedNames
      assertBool "suc should be exported" $ "suc" `elem` exportedNames
      -- erased reexports disappear
      assertBool "erased definitions should not be exported" $
        all (`notElem` exportedNames) ["lzero", "lsuc", "_⊔_", "Setω"]
      -- remaining reexports have an indexed target
      assertBool "reexports should reference indexed definitions" $
        all (\e -> e.canonicalName `S.member` indexedNames) exports
  , testCase "progress events cover both phases of every library" do
      fixture <- getDataFileName "test/fixtures/reexports"
      events <- newIORef []
      _ <-
        Index.index (config fixture) silentLogger (\e -> modifyIORef events (e :))
          (Foldl.generalize Foldl.length)
      events <- reverse <$> readIORef events

      let steps library phase =
            [e.step | e <- events, e.library == library, e.phase == phase]
          modules library phase =
            [path | Index.ModuleFinished _ _ path _ <- steps library phase]
          isDefinition = \case Index.DefinitionTranslated {} -> True; _ -> False

      for_ [Index.Collect, Index.Translate] \phase -> do
        case steps "reexports-test" phase of
          Index.LibraryStarted 1 : _ -> pure ()
          s -> assertFailure $ "unexpected first step: " <> show (take 1 s)
        case reverse (steps "reexports-test" phase) of
          Index.LibraryFinished 1 _ : _ -> pure ()
          s -> assertFailure $ "unexpected last step: " <> show (take 1 s)
        length (modules "reexports-test" phase) @?= 1
        -- the primitive library is traversed as well
        assertBool "agda-builtins modules" $ not $ null $ modules "agda-builtins" phase

      assertBool "definition events in the translate phase" $
        any isDefinition (steps "reexports-test" Index.Translate)
      assertBool "no definition events in the collect phase" $
        not $ any isDefinition (steps "reexports-test" Index.Collect)
  ]
  where
    config fixture = Index.Config [Index.LibraryConfig Index.None fixture]

    silentLogger :: Index.Logger
    silentLogger _ _ = pure ()

    allDefinitions :: [DB.LibraryFragment] -> [DB.Definition]
    allDefinitions = concatMap (.definitions)

    exportsFrom :: TS.ModuleName -> [DB.LibraryFragment] -> [DB.Export]
    exportsFrom name fragments =
      [ e
      | f <- fragments
      , e <- f.exports
      , e.exportAs.moduleName == name
      ]
