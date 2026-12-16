/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Selection of the common comparison length among twentieth powers (pl:3292–3296). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

/-- Select a twentieth power with intrinsic scale comparable to the prescribed threshold. -/
theorem iterate_select_scale (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (k₀ : ℕ) (hk₀ : 2 ≤ k₀) :
    ∃ c D Y : ℝ, 0 < c ∧ 0 < D ∧ 0 < Y ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ y : ℝ, Y ≤ y →
      ∃ k : ℕ, k₀ ≤ k ∧
        y ≤ scaleR μ ((k : ℝ) ^ 20) t ∧ scaleR μ ((k : ℝ) ^ 20) t ≤ 1024 * y ∧
        (y / D) ^ 2 ≤ (k : ℝ) ^ 20 ∧
        c * (((k : ℝ) ^ 20) ^ (1 / 4 : ℝ)) ≤ scaleR μ ((k : ℝ) ^ 20) t := by
  obtain ⟨c, hc, hg⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨D, hD, hD₁⟩ := profileCost_scaleR_one_upper μ
  have hk₀r : (1 : ℝ) ≤ k₀ := by exact_mod_cast (show 1 ≤ k₀ by omega)
  let Y := Real.sqrt ((k₀ : ℝ) ^ 20) * D + 1
  refine ⟨c, D, Y, hc, hD, by dsimp [Y]; positivity, ?_⟩
  intro t ht y hy
  have hu (k : ℕ) (hk : 1 ≤ k) :
      scaleR μ ((k : ℝ) ^ 20) t ≤ Real.sqrt ((k : ℝ) ^ 20) * D := by
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h := (hg t ht 1 ((k : ℝ) ^ 20) le_rfl (one_le_pow₀ hkr)).2.1
    rw [div_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hD₁ t (ht.trans (by norm_num))) (Real.sqrt_nonneg _))
  have hstart : scaleR μ ((k₀ : ℝ) ^ 20) t < y := by
    exact (hu k₀ (by omega)).trans_lt (by dsimp [Y] at hy; linarith)
  have he : ∃ k : ℕ, k₀ ≤ k ∧ y ≤ scaleR μ ((k : ℝ) ^ 20) t := by
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul_atTop hc).eventually
        (eventually_ge_atTop y))
    obtain ⟨k, hk⟩ := exists_nat_ge T
    let j := max k k₀
    have hj : (1 : ℝ) ≤ j := hk₀r.trans (by exact_mod_cast le_max_right k k₀)
    have hTj : T ≤ (j : ℝ) ^ 20 := hk.trans
      ((by exact_mod_cast le_max_left k k₀ : (k : ℝ) ≤ j).trans (le_self_pow₀ hj (by decide)))
    exact ⟨j, le_max_right _ _, (hT _ hTj).trans
      (hg t ht 1 _ le_rfl (one_le_pow₀ hj)).2.2⟩
  let k := Nat.find he
  have hk := Nat.find_spec he
  change k₀ ≤ k ∧ _ at hk
  by_cases hkk : k = k₀
  · exact False.elim (hstart.not_ge (hkk ▸ hk.2))
  have hpred : k₀ ≤ k - 1 := by omega
  have hp₁ : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ k - 1 by omega)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hprelt : scaleR μ (((k - 1 : ℕ) : ℝ) ^ 20) t < y := by
    exact lt_of_not_ge (fun h => Nat.find_min he (show k - 1 < k by omega) ⟨hpred, h⟩)
  have hcast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have htwo : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 2 * (k - 1) by omega)
  have hratio : (k : ℝ) ^ 20 / ((k - 1 : ℕ) : ℝ) ^ 20 ≤ (2 : ℝ) ^ 20 := by
    apply (div_le_iff₀ (by positivity)).2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) htwo _
  have hsqrt : Real.sqrt ((k : ℝ) ^ 20 / ((k - 1 : ℕ) : ℝ) ^ 20) ≤ 1024 := by
    refine (Real.sqrt_le_sqrt hratio).trans ?_
    have hnum : (2 : ℝ) ^ 20 = (1024 : ℝ) ^ 2 := by norm_num
    rw [hnum, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1024)]
  have hprev : 0 ≤ scaleR μ (((k - 1 : ℕ) : ℝ) ^ 20) t :=
    (by positivity : 0 ≤ c * ((((k - 1 : ℕ) : ℝ) ^ 20) ^ (1 / 4 : ℝ))).trans
      (hg t ht 1 _ le_rfl (one_le_pow₀ hp₁)).2.2
  have htop : scaleR μ ((k : ℝ) ^ 20) t ≤ 1024 * y := calc
    _ ≤ Real.sqrt ((k : ℝ) ^ 20 / ((k - 1 : ℕ) : ℝ) ^ 20) *
        scaleR μ (((k - 1 : ℕ) : ℝ) ^ 20) t :=
      (hg t ht _ _ (one_le_pow₀ hp₁) (pow_le_pow_left₀ (by positivity) hcast _)).2.1
    _ ≤ 1024 * y := mul_le_mul hsqrt hprelt.le hprev (by norm_num)
  have hlower : (y / D) ^ 2 ≤ (k : ℝ) ^ 20 := by
    have h := (div_le_iff₀ hD).2 (hk.2.trans (hu k (by omega)))
    have hy₀ : 0 ≤ y := (show 0 ≤ Y by dsimp [Y]; positivity).trans hy
    calc
      _ ≤ (Real.sqrt ((k : ℝ) ^ 20)) ^ 2 := pow_le_pow_left₀ (div_nonneg hy₀ hD.le) h _
      _ = _ := Real.sq_sqrt (by positivity)
  exact ⟨k, hk.1, hk.2, htop, hlower, (hg t ht 1 _ le_rfl (one_le_pow₀ hk₁)).2.2⟩

end FPPCurvature
