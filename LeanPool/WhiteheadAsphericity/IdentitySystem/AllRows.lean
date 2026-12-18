/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Doubling

/-! No positivity hypothesis is needed in the diagram application.
An inactive generator may still occur in active rows. Keep its full output
block and omit only its incidence constraint. -/

@[expose] public section

noncomputable section
namespace IdentitySystem.Fixed
open OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy OAI.KervaireFixed
open scoped ContDiff Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {K L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (L i)]

/-- Indices whose corresponding matrix space has positive dimension. -/
abbrev Live (K : ι → Type) [∀ i, Fintype (K i)] :=
  {i : ι // 0 < Fintype.card (K i)}

/-- The coordinate type of a row with positive dimension. -/
abbrev LiveSize (K : ι → Type) [∀ i, Fintype (K i)] (i : Live K) := K i.val

/-- Extend a tuple of live unitary blocks by the identity on the remaining rows. -/
def extend (K : ι → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] :
    UMap (Inputs (LiveSize K)) (Inputs K) where
  toFun X i := if h : 0 < Fintype.card (K i) then X ⟨i, h⟩ else 1
  smooth := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : 0 < Fintype.card (K i)
    · simp only [dite_eq_left h]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => Mat (LiveSize K i)) ⟨i, h⟩).contDiff
    · simp only [dite_eq_right h]
      exact contDiff_const
  unitary X := by
    have hu (i : ι) :
        (if h : 0 < Fintype.card (K i) then X.val ⟨i, h⟩ else 1) ∈ unitary (Mat (K i)) := by
      split
      · exact eval_unitary X _
      · exact one_mem _
    exact ⟨funext (fun i => (hu i).1), funext (fun i => (hu i).2)⟩

/-- Restrict the inputs of a unitary map to the rows with positive dimension. -/
def onLive {D : Type} [Fintype D] [DecidableEq D] (U : UMap (Inputs K) (Mat D)) :
    UMap (Inputs (LiveSize K)) (Mat D) where
  toFun X := U (extend K X)
  smooth := U.smooth.comp (extend K).smooth
  unitary X := U.unitary ⟨_, (extend K).unitary X⟩

/-- Choose all return maps, including those on rows with zero copies. -/
theorem simultaneous_all (U : ∀ i, UMap (Inputs K) (Mat (L i)))
    (Y : ∀ j, unitary (Mat (K j ⊕ PairSize L j))) :
    ∃ X : unitary (Inputs K), ∀ j, Fintype.card (K j) ≤
      fixedDim ((mixUnitary X U j).val * (Y j).val) := by
  let : ∀ i : Live K, Nonempty (LiveSize K i) := fun i => Fintype.card_pos_iff.mp i.property
  obtain ⟨X, hX⟩ := simultaneous_fixed_smooth (K := LiveSize K) (L := fun i => L i.val)
    (fun i => onLive (U i.val)) (fun i => Y i.val)
  refine ⟨⟨_, (extend K).unitary X⟩, fun j => ?_⟩
  by_cases h : 0 < Fintype.card (K j)
  · have hj : extend K X.val j = X.val ⟨j, h⟩ := dite_eq_left h
    simp only [mixUnitary, hj]
    exact hX ⟨j, h⟩
  · exact (Nat.eq_zero_of_not_pos h).le.trans (Nat.zero_le _)

/-- Full fixed-dimension bound after doubling, with every variable retained. -/
theorem fixed_lower_bound_all [DecidableEq ι] (U : ∀ i, UMap (Inputs K) (Mat (L i)))
    (Y : ∀ j, unitary (Mat (K j ⊕ PairSize L j))) :
    ∃ X : unitary (Inputs K), 2 * (∑ j, Fintype.card (K j)) ≤
      fixedDim (Matrix.blockDiagonal' (fun j => bothSigns (mixUnitary X U j) (Y j))) := by
  obtain ⟨X, hX⟩ := simultaneous_all U Y
  exact ⟨X, sum_doubled (mixUnitary X U) Y (fun j => Fintype.card (K j)) hX⟩

end IdentitySystem.Fixed
