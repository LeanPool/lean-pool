/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Count.Availability
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Curvature.Exchange.Count.Absorption
import LeanPool.FPPFluctuations.Curvature.Exchange.Count.Charge
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Basic.ENNReal.BigOperators

/-! The first-success moment estimate for one weighted pair of sites (pl:5113–5131). -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace FPPCurvature

variable {Ω Ξ : Type*}

private theorem exp_firstSuccess_at {J j : ℕ} {G : ℕ → Set Ω} {z z' : Ω}
    (hj : j < J) (hz : j < firstSuccess J G z) (hnow : z' ∈ G j)
    (hprior : ∀ i < j, z' ∈ G i ↔ z ∈ G i) : firstSuccess J G z' = j := by
  refine (firstSuccess_eq_iff hj).2 ⟨hnow, fun i hi hzi => ?_⟩
  have hn : firstSuccess J G z < J := (firstSuccess_lt_iff J G z).2
    ⟨i, hi.trans hj, (hprior i hi).1 hzi⟩
  have he := (firstSuccess_eq_iff hn).1 (rfl : firstSuccess J G z = firstSuccess J G z)
  exact he.2 i (hi.trans hz) ((hprior i hi).1 hzi)

private theorem exp_availCount_eq {L : ℕ → Set Ω} {j : ℕ} {z z' : Ω}
    (h : ∀ i < j, z' ∈ L i ↔ z ∈ L i) : availCount L j z' = availCount L j z := by
  classical
  unfold availCount
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

private theorem exp_pow_telescope (J : ℕ) (G L : ℕ → Set Ω) {w : ℝ} (hw : 1 < w)
    (z : Ω) :
    ENNReal.ofReal w ^ availBeforeSuccess J G L z =
      1 + ENNReal.ofReal (w - 1) * ∑ j ∈ Finset.range J,
        ({y | j < firstSuccess J G y} ∩ L j).indicator
          (fun y => ENNReal.ofReal w ^ availCount L j y) z := by
  classical
  let A (j : ℕ) := {y | j < firstSuccess J G y} ∩ L j
  let f (j : ℕ) := (A j).indicator (fun y => w ^ availCount L j y) z
  have hw0 : 0 ≤ w := by linarith
  have hf (j : ℕ) : 0 ≤ f j := by
    dsimp only [f]
    by_cases h : z ∈ A j
    · rw [indicator_of_mem h]
      exact pow_nonneg hw0 _
    · rw [indicator_of_notMem h]
  have hcast (j : ℕ) : ENNReal.ofReal (f j) =
      (A j).indicator (fun y => ENNReal.ofReal w ^ availCount L j y) z := by
    dsimp only [f]
    by_cases h : z ∈ A j
    · rw [ indicator_of_mem h, indicator_of_mem h, ENNReal.ofReal_pow hw0]
    · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero]
  have hreal : w ^ availBeforeSuccess J G L z = 1 + (w - 1) * ∑ j ∈ Finset.range J, f j := by
    have h := sub_one_mul_sum_availCount J G L w z
    change (w - 1) * (∑ j ∈ Finset.range J, f j) = _ at h
    linarith only [h]
  rw [← ENNReal.ofReal_pow hw0, hreal, ENNReal.ofReal_add zero_le_one
    (mul_nonneg (sub_nonneg.mpr hw.le) (Finset.sum_nonneg fun j _ => hf j)),
    ENNReal.ofReal_one, ENNReal.ofReal_mul (sub_nonneg.mpr hw.le),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => hf j)]
  simp_rw [hcast]
  rfl

variable [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Absorb the charges into the exponential moment at one site pair. -/
theorem exp_weighted_moment_le {ν : Measure Ω}
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    (J : ℕ) (G L : ℕ → Set Ω) (U : Set Ω) (W : Ω → ℝ≥0∞)
    (hG : ∀ j < J, MeasurableSet (G j)) (hL : ∀ j < J, MeasurableSet (L j))
    (hU : MeasurableSet U) (hW : Measurable W) {C p : ℝ≥0∞} (hp : p ≠ 0)
    (changeAt : ℕ → Ω × Ξ → Ω)
    (hchange : ∀ j < J, Measurable (changeAt j))
    (hmap : ∀ j < J, (ν.prod ρ).map (changeAt j) ≤ C • ν)
    (hpreserve : ∀ j < J, ∀ᵐ z ∂ν, z ∈ U → z ∈ L j →
      p ≤ ρ {u | changeAt j (z, u) ∈ G j ∧ W (changeAt j (z, u)) = W z ∧
        ∀ i < j, (changeAt j (z, u) ∈ L i ↔ z ∈ L i) ∧
          (changeAt j (z, u) ∈ G i ↔ z ∈ G i)})
    {w : ℝ} (hw : 1 < w) (hc : ENNReal.ofReal (w - 1) * (C / p) ≤ 1 / 2) :
    (∫⁻ z, W z * ENNReal.ofReal w ^ availBeforeSuccess J G L z ∂ν) ≤
      2 * (∫⁻ z, W z ∂ν) + 2 * ENNReal.ofReal w ^ J * ∫⁻ z in Uᶜ, W z ∂ν := by
  classical
  let S (j : ℕ) : Set Ω := {z | firstSuccess J G z = j}
  let E (j : ℕ) : Set Ω := U ∩ ({z | j < firstSuccess J G z} ∩ L j)
  let f (j : ℕ) (z : Ω) := W z * ENNReal.ofReal w ^ availCount L j z
  let F (z : Ω) := W z * ENNReal.ofReal w ^ availBeforeSuccess J G L z
  have hS (j : ℕ) : MeasurableSet (S j) := measurableSet_firstSuccess_eq hG j
  have hfirst : Measurable (firstSuccess J G) := measurable_to_countable' hS
  have hE (j : ℕ) (hj : j < J) : MeasurableSet (E j) :=
    hU.inter ((measurableSet_lt measurable_const hfirst).inter (hL j hj))
  have hf (j : ℕ) (hj : j ≤ J) : Measurable (f j) := by
    let L' (i : ℕ) := if i < J then L i else ∅
    have hL' (i : ℕ) : MeasurableSet (L' i) := by
      by_cases hi : i < J
      · simpa only [L', ite_eq_left hi] using hL i hi
      · simp only [L', ite_eq_right hi, MeasurableSet.empty]
    have heq : availCount L j = availCount L' j := by
      funext z
      unfold availCount
      congr 1
      apply Finset.filter_congr
      intro i hi
      simp only [L', ite_eq_left ((Finset.mem_range.mp hi).trans_le hj)]
    unfold f
    rw [heq]
    exact hW.mul ((Measurable.of_discrete (f := fun n : ℕ => ENNReal.ofReal w ^ n)).comp
      (measurable_availCount hL' j))
  have hcharge (j : ℕ) (hj : j < J) :
      ∫⁻ z in E j, f j z ∂ν ≤ C / p * ∫⁻ z in S j, f j z ∂ν := by
    refine setLIntegral_le_of_change (hchange j hj) (hmap j hj) (hE j hj) (hS j) (hf j hj.le) hp ?_
    filter_upwards [hpreserve j hj] with z hz hzE
    refine (hz hzE.1 hzE.2.2).trans (measure_mono ?_)
    intro u hu
    change changeAt j (z, u) ∈ S j ∧ f j z ≤ f j (changeAt j (z, u))
    exact ⟨exp_firstSuccess_at hj hzE.2.1 hu.1 (fun i hi => (hu.2.2 i hi).2),
      le_of_eq (by dsimp only [f]; rw [hu.2.1, exp_availCount_eq (fun i hi => (hu.2.2 i hi).1)])⟩
  have hright : (∑ j ∈ Finset.range J, ∫⁻ z in S j, f j z ∂ν) ≤ ∫⁻ z, F z ∂ν := by
    simp_rw [← lintegral_indicator (hS _)]
    rw [← lintegral_finsetSum _ (fun j hj => (hf j (Finset.mem_range.mp hj).le).indicator (hS j))]
    apply lintegral_mono
    intro z
    change (∑ j ∈ Finset.range J, (S j).indicator (f j) z) ≤ F z
    by_cases hz : firstSuccess J G z < J
    · rw [Finset.sum_eq_single_of_mem (firstSuccess J G z) (Finset.mem_range.mpr hz)
        (fun j _ hj => indicator_of_notMem (fun hm : z ∈ S j => hj (show firstSuccess J G z =
          j from hm).symm) (f j)),
        indicator_of_mem (show z ∈ S (firstSuccess J G z) from rfl)]
      exact le_rfl
    · have hzero : (∑ j ∈ Finset.range J, (S j).indicator (f j) z) = 0 :=
        Finset.sum_eq_zero fun j hj => indicator_of_notMem
          (fun hm : z ∈ S j => hz ((show firstSuccess J G z = j from hm).symm ▸ Finset.mem_range.mp
            hj)) (f j)
      rw [hzero]
      exact zero_le
  have hleft : (∑ j ∈ Finset.range J, ∫⁻ z in E j, f j z ∂ν) ≤ C / p * ∫⁻ z, F z ∂ν := by
    calc
      _ ≤ ∑ j ∈ Finset.range J, C / p * ∫⁻ z in S j, f j z ∂ν :=
        Finset.sum_le_sum fun j hj => hcharge j (Finset.mem_range.mp hj)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_right hright _
  have hw1 : 1 ≤ ENNReal.ofReal w := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hw.le
  have hpow (z : Ω) : ENNReal.ofReal w ^ availBeforeSuccess J G L z ≤ ENNReal.ofReal w ^ J := by
    apply pow_le_pow_right' hw1
    exact (Finset.card_filter_le _ _).trans ((Finset.card_range _).le.trans (firstSuccess_le J G z))
  have hbound : (∫⁻ z, F z ∂ν) ≤ ENNReal.ofReal w ^ J * ∫⁻ z, W z ∂ν := by
    rw [← lintegral_const_mul _ hW]
    exact lintegral_mono fun z => by
      rw [mul_comm (ENNReal.ofReal w ^ J)]
      exact mul_le_mul_right (hpow z) _
  by_cases htop : (∫⁻ z, W z ∂ν) = ⊤
  · rw [htop]
    simp
  have hfin : (∫⁻ z, F z ∂ν) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) htop) hbound
  have hmE (j : ℕ) (hj : j ∈ Finset.range J) :
      Measurable ((E j).indicator (f j)) :=
    (hf j (Finset.mem_range.mp hj).le).indicator (hE j (Finset.mem_range.mp hj))
  let M := ENNReal.ofReal w ^ J
  let a := ENNReal.ofReal (w - 1)
  have hpoint (z : Ω) :
      F z ≤ W z + a * (∑ j ∈ Finset.range J, (E j).indicator (f j) z) + M * Uᶜ.indicator W z := by
    by_cases hz : z ∈ U
    · have hterm (j : ℕ) : (E j).indicator (f j) z = W z *
          ({y | j < firstSuccess J G y} ∩ L j).indicator
            (fun y => ENNReal.ofReal w ^ availCount L j y) z := by
        by_cases hj : z ∈ {y | j < firstSuccess J G y} ∩ L j
        · rw [indicator_of_mem (show z ∈ E j from ⟨hz, hj⟩), indicator_of_mem hj]
        · rw [indicator_of_notMem (fun hm : z ∈ E j => hj hm.2), indicator_of_notMem hj, mul_zero]
      simp_rw [hterm]
      unfold F a
      rw [exp_pow_telescope J G L hw z, mul_add, mul_one, ← Finset.mul_sum,
        ← mul_assoc, mul_comm (W z) (ENNReal.ofReal (w - 1)), mul_assoc,
        indicator_of_notMem (show z ∉ Uᶜ from fun h => h hz), mul_zero, add_zero]
    · rw [indicator_of_mem (show z ∈ Uᶜ from hz)]
      exact (by rw [mul_comm]; exact mul_le_mul_right (hpow z) _ : F z ≤ M * W z).trans
        (le_add_self)
  have hsum : Measurable (fun z => ∑ j ∈ Finset.range J, (E j).indicator (f j) z) :=
    Finset.measurable_sum _ hmE
  have hmeas : Measurable (fun z => W z + a * ∑ j ∈ Finset.range J, (E j).indicator (f j) z) :=
    hW.add (measurable_const.mul hsum)
  have hI : (∫⁻ z, F z ∂ν) ≤ (∫⁻ z, W z ∂ν) + (a * (C / p)) * (∫⁻ z, F z ∂ν) +
      M * ∫⁻ z in Uᶜ, W z ∂ν := calc
    _ ≤ ∫⁻ z, W z + a * (∑ j ∈ Finset.range J, (E j).indicator (f j) z) +
          M * Uᶜ.indicator W z ∂ν := lintegral_mono hpoint
    _ = (∫⁻ z, W z ∂ν) + a * (∑ j ∈ Finset.range J, ∫⁻ z in E j, f j z ∂ν) +
          M * ∫⁻ z in Uᶜ, W z ∂ν := by
      rw [lintegral_add_left hmeas, lintegral_add_left hW,
        lintegral_const_mul _ hsum, lintegral_const_mul _ (hW.indicator hU.compl),
        lintegral_indicator hU.compl, lintegral_finsetSum _ hmE]
      exact congrArg (fun y => (∫⁻ z, W z ∂ν) + a * y + M * ∫⁻ z in Uᶜ, W z ∂ν)
        (Finset.sum_congr rfl fun j hj => lintegral_indicator (hE j (Finset.mem_range.mp hj)) (f j))
    _ ≤ _ := by
      rw [mul_assoc]
      exact add_le_add_left (add_le_add_right (mul_le_mul_right hleft _) _) _
  simpa only [mul_assoc] using le_two_mul_add_of_le_add_mul hfin hc hI

end FPPCurvature
