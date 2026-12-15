/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegHistory.Schedule
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Scale ratios on the geometric schedule

A uniform lower scale power gives the two ratios needed for the history
bound (regularity.tex, lines 387–391).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem reg_history_exists_scale_ratio (μ : PtNorm 1) {β c ρ : ℝ} (hβ : 0 < β)
    (hc : 0 < c) (hρ : 0 < ρ) :
    ∃ (L : ℕ) (_hL : 2 ≤ L), ∀ t : ℝ,
      (∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ β * scaleR μ r t ≤ scaleR μ s t) →
      ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ,
        ρ * regLagScale μ t L n j ≤ regLagScale μ t L n (j + 1) := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((ρ / c) ^ (1 / β))
  let L := K + 2
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hLr : (ρ / c) ^ (1 / β) ≤ ((L - 1 : ℕ) : ℝ) :=
    hK.trans (by exact_mod_cast (show K ≤ L - 1 by dsimp [L]; omega))
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hLr hβ.le
  rw [← Real.rpow_mul (by positivity : 0 ≤ ρ / c), one_div_mul_cancel hβ.ne', Real.rpow_one] at hpow
  refine ⟨L, hL, fun t ht n hn j => ?_⟩
  let r : ℝ := ((regLag L n (j + 1) - regLag L n j : ℕ) : ℝ)
  let s : ℝ := ((regLag L n (j + 2) - regLag L n (j + 1) : ℕ) : ℝ)
  have hr : 1 ≤ r := by
    dsimp [r]
    exact_mod_cast Nat.one_le_of_lt (regLag_gap_pos hL hn j)
  have hmul : ((L - 1 : ℕ) : ℝ) * r ≤ s := by
    dsimp [r, s]
    exact_mod_cast regLag_gap_mul_le (L := L) (n := n) j
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have h₁ : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ L - 1 by omega)
  have hrs : r ≤ s := (le_mul_of_one_le_left hr₀.le h₁).trans hmul
  have hu : ((L - 1 : ℕ) : ℝ) ≤ s / r := (le_div_iff₀ hr₀).mpr hmul
  have hv := hpow.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hu hβ.le)
  change ρ * scaleR μ r t ≤ scaleR μ s t
  apply le_trans _ (ht r s hr hrs)
  exact mul_le_mul_of_nonneg_right
    (by simpa only [mul_div_cancel₀ _ hc.ne'] using mul_le_mul_of_nonneg_left hv hc.le)
    (scaleR_spec μ hr₀ t).1.le

theorem reg_history_gap_ge {L n S : ℕ} (hL : 2 ≤ L) (hn : S ^ 4 ≤ n) (j : ℕ) :
    S ≤ regLag L n (j + 1) - regLag L n j := by
  apply le_trans _ (regLag_gap_ge_ceil hL j)
  change S ≤ ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊
  have hnR : (S : ℝ) ^ (4 : ℕ) ≤ n := by exact_mod_cast hn
  have hh := Real.rpow_le_rpow (by positivity) hnR (show 0 ≤ (1 / 4 : ℝ) by norm_num)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg S), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
    Real.rpow_one] at hh
  exact_mod_cast hh.trans (Nat.le_ceil _)

theorem reg_history_sum_scale_ratios (q : ℕ → ℝ) (hq : ∀ j, 0 < q j)
    {ρ ε : ℝ} (hε : 0 < ε) (hr : 1 + ε ≤ ρ * ε)
    (hstep : ∀ j, ρ * q j ≤ q (j + 1)) (j k : ℕ) :
    ∑ l ∈ Finset.Ico (j + 1) k, q j / q l ≤ ε := by
  have hmain (d j : ℕ) : ∑ l ∈ Finset.Ico (j + 1) (j + 1 + d), q j / q l ≤ ε := by
    induction d generalizing j with
    | zero => simpa only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty] using hε.le
    | succ d ih =>
      have he : j + 1 + (d + 1) = j + 1 + 1 + d := by omega
      rw [he, Finset.sum_eq_sum_Ico_succ_bot (by omega : j + 1 < j + 1 + 1 + d)]
      have hfactor (l : ℕ) : q j / q l = (q j / q (j + 1)) * (q (j + 1) / q l) := by
        field_simp [(hq (j + 1)).ne']
      calc
        _ = (q j / q (j + 1)) * (1 + ∑ l ∈ Finset.Ico (j + 1 + 1) (j + 1 + 1 + d),
            q (j + 1) / q l) := by
          rw [mul_add, mul_one, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun l _ => hfactor l
        _ ≤ (q j / q (j + 1)) * (1 + ε) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (ih (j + 1)) _) (div_nonneg (hq j).le (hq (j
            + 1)).le)
        _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (hq (j + 1))]
          calc
            _ ≤ q j * (ρ * ε) := mul_le_mul_of_nonneg_left hr (hq j).le
            _ = (ρ * q j) * ε := by ring
            _ ≤ ε * q (j + 1) := by
              rw [mul_comm ε]
              exact mul_le_mul_of_nonneg_right (hstep j) hε.le
  by_cases hk : j + 1 ≤ k
  · simpa only [Nat.add_sub_of_le hk] using hmain (k - (j + 1)) j
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
    exact hε.le

end FPPLattice
