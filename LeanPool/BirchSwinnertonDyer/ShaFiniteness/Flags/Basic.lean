/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Scores

/-! # Flag structures on rank lattices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR
universe u

/-- Witness to existence of a geometry of flags on L. -/
structure HasFlags (L : Type u) [RankLat L] where
  /-- The type of flags witnessing the geometry on `L`. -/
  X : Type u
  /-- The `BTCone` structure on the type of flags. -/
  [cone : BTCone X]
  /-- The cut of a flag at a real level, as an element of `L`. -/
  cut : X → ℝ → L
  /-- The indicator flag of an element of `L`. -/
  ind : L → X
  reads : ReadsCuts cut ind

/-- Extension of the cut, displacement and score interfaces asserting that every rank lattice has
flags. -/
class FlagTheory : Prop extends CutAPI.{u}, DisplAPI.{u}, ScoreAPI.{u} where
  has (L : Type u) [RankLat L] : Nonempty (HasFlags L)

/-- Type-indexed synonym (delays universe instantiation). Usually it suffices to
assume `[FlagTheory.{u}]` in downstream proofs. -/
class FTh (X : Type u) : Prop where
  theory : FlagTheory.{u}

instance (X : Type u) [FlagTheory.{u}] : FTh X := ⟨inferInstance⟩

variable (L : Type u) [RankLat L] [FTh L]

theorem hasFlags_nonempty : Nonempty (HasFlags L) :=
  (FTh.theory L).has L

/-- The cone of flags on L. `Obj (F L)` is definitionally L. -/
def F : Type u := (hasFlags_nonempty L).some.X

attribute [local instance] HasFlags.cone in
instance : Flags (F L) := (hasFlags_nonempty L).some.reads.toFlags

lemma obj_F : Obj (F L) = L := rfl

lemma rate_F : rate (F L) = total L := by
  let := FTh.theory L
  exact (total_obj (X := F L)).symm

variable {L}

/-- Shorthand `ind (X := F L)`. -/
abbrev indic (U : L) : F L := ind U

end OAI.NumberTheory.ShaFiniteness
