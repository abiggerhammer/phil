From Stdlib Require Import Extraction.
From Phil.Surface Require Import GrammarAstPrimitiveGenericKindPilot.

Extraction Language Haskell.
Set Extraction Output Directory ".".
Extract Inductive bool => "Prelude.Bool" [ "Prelude.True" "Prelude.False" ].
Extract Inductive list => "[]" [ "[]" "(:)" ].

Extraction "SurfaceGrammarPrimitiveGenericKindPilotKernel" pilot_check.
