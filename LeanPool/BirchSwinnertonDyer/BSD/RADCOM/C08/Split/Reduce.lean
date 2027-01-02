/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Test
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Sync
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.ProductDefs

/-!
# Reduction to groups with exchangeable alignment
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

/-- Every cocycle labelling over an alignable compact group with bi-invariant metric splits. -/
def AlignSplitting (C : Sheet) [C.Tensor] [C.Length] [C.Ranked] : Prop :=
  ∀ (K : Type) [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K],
    Bi K → Exchange.Alignable K →
    ∀ {X : C.Ob}, 0 < X.rk → ∀ L : Label (X * X).End K, L.IsCocycle →
      ∃ M : Label X.End K, L.Splits M

/-- Task interface: splitting for alignable groups implies splitting of representations. -/
class ReduceTask : Prop where
  reduce (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] : AlignSplitting C → RepSplitting C

end OAI.NumberTheory.BSD.RADCOM.Split
