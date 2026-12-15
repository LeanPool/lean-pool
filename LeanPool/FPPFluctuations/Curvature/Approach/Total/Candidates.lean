/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import Mathlib.Data.Int.Interval

/-! The number of available fine locations before testing the field. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

open Classical in
/-- The deterministic spatial and end-distance conditions of the encounter locations. -/
@[expose] noncomputable def encounterCandidates (n L d : ℕ) (a b : ℤ)
    (Rstar : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc a b) ×ˢ (Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3))).filter fun ij =>
    Rstar ≤ (((ij.1 - a) * L : ℤ) : ℝ) ∧ Rstar ≤ (((b - ij.1) * L : ℤ) : ℝ) ∧
    |ij.2 * (d : ℤ)| ≤ (n : ℤ) ^ 3

theorem encounterCandidates_card_le {n L d : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (hm : m ≤ 3 * (n : ℤ) ^ 2) (Rstar : ℝ) :
    (encounterCandidates n L d 0 m Rstar).card ≤ 12 * n ^ 5 := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have hnm : (1 : ℤ) ≤ n := by omega
  have hn₂ : (1 : ℤ) ≤ (n : ℤ) ^ 2 := one_le_pow₀ hnm
  have hn₃ : (1 : ℤ) ≤ (n : ℤ) ^ 3 := one_le_pow₀ hnm
  have h₁ : (m + 1 - 0).toNat ≤ 4 * n ^ 2 := by
    exact Int.toNat_le.mpr (by push_cast; linarith only [hm, hn₂])
  have h₂ : ((n : ℤ) ^ 3 + 1 - -(n : ℤ) ^ 3).toNat ≤ 3 * n ^ 3 := by
    exact Int.toNat_le.mpr (by push_cast; linarith only [hn₃])
  have h₃ : (4 * n ^ 2) * (3 * n ^ 3) = 12 * n ^ 5 := by ring
  exact (Nat.mul_le_mul h₁ h₂).trans_eq h₃

theorem encounterSet_subset_candidates (μ : PtNorm 1) (t : ℝ) (n L : ℕ) (a b : ℤ)
    (f g : Fin 2 → ℤ → EReal) (Pstar Rstar : ℝ) (ω : Config 1) :
    encounterSet μ t n L a b f g Pstar Rstar ω ⊆
      encounterCandidates n L ⌊scaleW μ L t⌋₊ a b Rstar := by
  classical
  intro o ho
  obtain ⟨hm, h₁, h₂, h₃, _⟩ := Finset.mem_filter.mp ho
  exact Finset.mem_filter.mpr ⟨hm, h₁, h₂, h₃⟩

end FPPCurvature
