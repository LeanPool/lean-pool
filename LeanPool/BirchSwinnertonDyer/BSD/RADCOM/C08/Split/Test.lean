/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.LabelDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Split.Pair

/-!
# The bipartite test
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

/-- Bi-invariant metric. -/
structure Bi (K : Type*) [MetricSpace K] [Group K] : Prop where
  left (a b c : K) : dist (a * b) (a * c) = dist b c
  right (a b c : K) : dist (a * c) (b * c) = dist a b

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked]
  {B H : C.Ob} {K : Type*} [MeasurableSpace K]

/-- The two column test placements of the labelling `T` commute. -/
def TestCol (T : Label (B * B * H).End K) : Prop :=
  ((Slot.test₁ B H).lab T).Commutes ((Slot.test₂ B H).lab T)

/-- Bipartite test. -/
structure Test (T : Label (B * B * H).End K) : Prop where
  col : TestCol T
  row : TestCol ((Slot.revTest B H).lab T)

end OAI.NumberTheory.BSD.RADCOM.Split
