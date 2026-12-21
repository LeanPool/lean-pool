/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSmallComponentRealize
public import LeanPool.NoisyCubicShell.U1.ThermalTwoCopyDeletion

/-! # Cubic Wrapping Aggregate -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The finite spin law with activity u, before the thermodynamic limit. -/
def torusSyndromeLaw (N : ℕ) [NeZero N] (u : ℝ) (q : TorusSpin N) : ℝ :=
  torusSpinWeight N u q / (∑ q' : TorusSpin N, torusSpinWeight N u q')

theorem torusSyndromeLaw_nonneg (N : ℕ) [NeZero N] (u : ℝ) (hu : 0 ≤ u) (q : TorusSpin N) :
    0 ≤ torusSyndromeLaw N u q :=
  div_nonneg (pow_nonneg hu _) (sum_nonneg fun _ _ => pow_nonneg hu _)

/-- Union bound summed over all nonempty finite subcollections, without treating
any chosen wrapped object's occupation as independent. -/
theorem nonempty_contour_weights_sum {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (a : Γ → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    (∑ S ∈ (univ : Finset (Finset Γ)).erase ∅, ∏ i ∈ S, a i) ≤ Real.exp (∑ i, a i) - 1 := by
  classical
  have he :=
    sum_erase_add (s := (univ : Finset (Finset Γ))) (f := fun S => ∏ i ∈ S, a i) (mem_univ ∅)
  rw [prod_empty] at he
  have hP : (∑ S : Finset Γ, ∏ i ∈ S, a i) = ∏ i, (1 + a i) := by
    simp [prod_one_add, powerset_univ]
  have h : (∏ i, (1 + a i)) ≤ Real.exp (∑ i, a i) :=
    by
    rw [Real.exp_sum]
    exact
      prod_le_prod₀ (fun i _ => by linarith [ha i])
        (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (a i))
  rw [← hP, ← he] at h
  linarith

/-- Realizable-union wrapping estimate. Each observed bad configuration supplies
a nonempty collection of large objects whose union is realizable and occupied.
The individual objects need not be realizable. The exact mass additivity is charged
only for the supplied collections, not arbitrary incompatible collections. -/
theorem torus_wrapping_union_bound {Γ : Type*} [Fintype Γ] (N : ℕ) [NeZero N]
    (u : ℝ) (hu : 0 ≤ u) (mass : Γ → ℕ) (Union : Finset Γ → TorusCheckPair N)
    (Bad : TorusSpin N → Prop)
    (hCover :
      ∀ q,
        Bad q →
          ∃ S : Finset Γ,
            S.Nonempty ∧
              Union S ∈ LinearMap.range (torusSyndrome N) ∧
                torusSyndromeMass N (Union S) = ∑ i ∈ S, mass i ∧
                  syndromeContained N (Union S) (torusSyndrome N q)) :
    finiteEventMass (torusSyndromeLaw N u) Bad ≤ Real.exp (∑ i, u ^ mass i) - 1 := by
  classical
  let F := (univ : Finset (Finset Γ)).erase ∅
  let E (S : Finset Γ) (q : TorusSpin N) : Prop :=
    Union S ∈ LinearMap.range (torusSyndrome N) ∧
      torusSyndromeMass N (Union S) = ∑ i ∈ S, mass i ∧
        syndromeContained N (Union S) (torusSyndrome N q)
  have hcov (q : TorusSpin N) (hq : Bad q) : ∃ S ∈ F, E S q :=
    by
    obtain ⟨S, hS, h₁, h₂, h₃⟩ := hCover q hq
    exact ⟨S, mem_erase.mpr ⟨hS.ne_empty, mem_univ _⟩, h₁, h₂, h₃⟩
  refine (finiteEventMass_cover_sum _ (torusSyndromeLaw_nonneg N u hu) _ F E hcov).trans ?_
  refine
    (sum_le_sum (fun S _ => ?_)).trans
      (nonempty_contour_weights_sum _ (fun i => pow_nonneg hu _))
  by_cases he :
    Union S ∈ LinearMap.range (torusSyndrome N) ∧
      torusSyndromeMass N (Union S) = ∑ i ∈ S, mass i
  · have hh := torusRealizable_deletion N u hu (Union S) he.1
    rw [he.2, ← prod_pow_eq_pow_sum] at hh
    exact
      (finiteEventMass_mono_pred _ (torusSyndromeLaw_nonneg N u hu) (fun _ h => h.2.2)).trans
        hh
  · have hh : ∀ q, ¬E S q := fun _ h => he ⟨h.1, h.2.1⟩
    simp [finiteEventMass, hh, prod_nonneg, hu]

end
end U1.Chi
