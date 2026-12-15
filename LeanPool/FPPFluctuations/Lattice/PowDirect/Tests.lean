/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowTest.Certificate
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing

/-! Dyadic choice of test radius and the constraints imposed by regularity. -/

public section

open scoped ENNReal

namespace FPPLattice

open CurvatureVariance

/-- A least dyadic radius above a real cutoff overshoots by at most a factor of two. -/
theorem pow_direct_exists_dyadic_ge {s : ℝ} (hs : 1 ≤ s) :
    ∃ r : ℕ, powDyadic r ∧ s ≤ r ∧ (r : ℝ) ≤ 2 * s := by
  classical
  have hex : ∃ j : ℕ, s ≤ (2 : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt s (show (1 : ℝ) < 2 by norm_num)
    exact ⟨j, hj.le⟩
  let j := Nat.find hex
  have hj : s ≤ (2 : ℝ) ^ j := Nat.find_spec hex
  refine ⟨2 ^ j, ⟨j, rfl⟩, by exact_mod_cast hj, ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat]
  by_cases hj₀ : j = 0
  · rw [hj₀, pow_zero]
    linarith only [hs]
  · have hj' : j - 1 + 1 = j := by omega
    have hlt : (2 : ℝ) ^ (j - 1) < s :=
      lt_of_not_ge (Nat.find_min hex (by omega))
    calc
      _ = (2 : ℝ) ^ (j - 1) * 2 := by rw [← pow_succ, hj']
      _ ≤ _ := by linarith only [hlt]

/-- Every point within a Euclidean test radius belongs to the test box. -/
theorem pow_direct_mem_box_of_norm_le {x z : Vertex 1} {r : ℕ}
    (h : ‖point z - point x‖ ≤ r) : z ∈ stripCompareBox x r := by
  apply pow_mem_box_iff.mpr
  have hfst := (stripCompare_abs_fst_le_norm (point z - point x)).trans h
  have hsnd := (stripCompare_abs_snd_le_norm (point z - point x)).trans h
  change |(z.1 : ℝ) - (x.1 : ℝ)| ≤ (r : ℝ) at hfst
  change |(z.2 0 : ℝ) - (x.2 0 : ℝ)| ≤ (r : ℝ) at hsnd
  exact ⟨by exact_mod_cast hfst, by exact_mod_cast hsnd⟩

/-- Regularity at arbitrarily large radii forces an enclosing test square.
When `K = 0` the square has radius one and misses vertices in a larger test ball. -/
theorem pow_direct_one_le_K_of_regularFrom {μ : PtNorm 1} {n K : ℕ} {x : Vertex 1}
    {A a l : ℝ} {ω : Config 1} (h : PowRegularFrom μ n x K A a l ω) : 1 ≤ K := by
  by_contra! hK
  have hK₀ : K = 0 := by omega
  obtain ⟨r, hr, hR, _⟩ := pow_direct_exists_dyadic_ge (show 1 ≤ max 2 l by
    exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
  have hr₂ : (2 : ℤ) ≤ r := by
    exact_mod_cast (show (2 : ℝ) ≤ r from (le_max_left _ _).trans hR)
  let z : Vertex 1 := (x.1 + 2, x.2)
  have hz : z ∈ stripCompareBox x r := by
    apply pow_mem_box_iff.mpr
    change |x.1 + 2 - x.1| ≤ _ ∧ |x.2 0 - x.2 0| ≤ _
    rw [add_sub_cancel_left, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), sub_self, abs_zero]
    exact ⟨hr₂, Int.natCast_nonneg r⟩
  have htest := h r hr ((le_max_right _ _).trans hR)
  have hfin := (htest.1 z hz z hz).1
  have htop : squareTime 1 x (K * r + 1) n false ω z z = ⊤ := by
    classical
    unfold squareTime
    refine le_antisymm le_top (le_iInf₂ fun γ hγ => ?_)
    have hx := (hγ.1 z γ.start_mem_support).1
    rw [hK₀] at hx
    change |((x.1 + 2 - x.1 : ℤ) : ℝ)| ≤ 1 * ((↑(0 : ℕ) : ℝ) * (r : ℝ) + 1) at hx
    rw [add_sub_cancel_left] at hx
    norm_num at hx
  exact hfin.ne htop

end FPPLattice
