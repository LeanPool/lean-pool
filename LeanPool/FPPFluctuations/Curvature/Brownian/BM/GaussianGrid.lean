/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Maximal
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Convex.Integral
import Mathlib.Basic.Real.Pointwise
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Gaussian increment laws on translated windows and the rounding error. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace FPPCurvature

theorem bm_gridWalk_zero {K : ℕ} (ξ : GridEdge K → ℝ) : gridWalk ξ 0 = 0 := by
  unfold gridWalk
  apply Finset.sum_eq_zero
  intro j _
  rw [gridCoeff, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]

theorem bm_abs_gridWalk_le {K d : ℕ} (ξ : GridEdge K → ℝ) (i : ℤ) (hi : |i| ≤ (d : ℤ)) :
    |gridWalk ξ i| ≤ gridWalkMax d ξ := by
  have hj : i ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hi)
  exact le_ciSup (Finite.bddAbove_range (fun j : ↥(Finset.Icc (-(d : ℤ)) (d : ℤ)) =>
    |gridWalk ξ j.val|)) ⟨i, hj⟩

theorem bm_gridWalkMax_nonneg {K : ℕ} (d : ℕ) (ξ : GridEdge K → ℝ) :
    0 ≤ gridWalkMax d ξ :=
  (abs_nonneg (gridWalk ξ 0)).trans (bm_abs_gridWalk_le ξ 0 (by simp))

private def bmEdgeTranslate {K d : ℕ} (a : ℤ)
    (ha : |a| + (d : ℤ) ≤ K) : GridEdge d ↪ GridEdge K where
  toFun j := ⟨a + j.val, by
    have hj := Finset.mem_Ico.mp j.property
    have hl := abs_le.mp (show |a| ≤ (K : ℤ) - d by omega)
    exact Finset.mem_Ico.mpr ⟨by linarith only [hj.1, hl.1], by linarith only [hj.2, hl.2]⟩⟩
  inj' := by
    intro i j h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    change a + i.val = a + j.val at he
    omega

private theorem bm_gridCoeff_translate (a i z : ℤ) :
    gridCoeff (a + i) z - gridCoeff a z = gridCoeff i (z - a) := by
  unfold gridCoeff
  split_ifs <;> first | omega | norm_num

private theorem bm_gridWalk_translate {K d : ℕ} (a : ℤ)
    (ha : |a| + (d : ℤ) ≤ K) (ξ : GridEdge K → ℝ) (i : ℤ) (hi : |i| ≤ (d : ℤ)) :
    gridWalk ξ (a + i) - gridWalk ξ a = gridWalk (ξ ∘ bmEdgeTranslate a ha) i := by
  classical
  let e := bmEdgeTranslate a ha
  simp only [gridWalk, ← Finset.sum_sub_distrib, ← sub_mul, bm_gridCoeff_translate]
  change (∑ j : GridEdge K, gridCoeff i (j.val - a) * ξ j) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  · simp only [Function.comp_apply, show ∀ j : GridEdge d, (e j).val - a = j.val from
      fun j => add_sub_cancel_left a j.val]
    rfl
  · intro j _ hj
    have hnot : ¬ -(d : ℤ) ≤ j.val - a ∨ ¬ j.val - a < (d : ℤ) := by
      by_contra hn
      push Not at hn
      apply hj
      refine Finset.mem_map.mpr ⟨⟨j.val - a, Finset.mem_Ico.mpr hn⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      change a + (j.val - a) = j.val
      omega
    have hib := abs_le.mp hi
    have hz : gridCoeff i (j.val - a) = 0 := by
      unfold gridCoeff
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hz, zero_mul]

private theorem bm_gaussian_translate {K d : ℕ} (a : ℤ) (ha : |a| + (d : ℤ) ≤ K)
    (v : ℝ≥0) :
    MeasurePreserving (fun ξ : GridEdge K → ℝ => ξ ∘ bmEdgeTranslate a ha)
      (gaussIncrLaw (GridEdge K) v) (gaussIncrLaw (GridEdge d) v) := by
  refine ⟨measurable_pi_iff.mpr (fun _ => measurable_pi_apply _), ?_⟩
  simpa only [gaussIncrLaw, Measure.infinitePi_eq_pi, Function.comp_def] using
    Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : GridEdge K => gaussianReal 0 v) (bmEdgeTranslate a ha).injective

theorem bm_integral_gaussian_minimum {I : Type*} [Finite I]
    {K d : ℕ} (hd : d ≤ K) (v : ℝ≥0) (y : I → ℤ) (hy : ∀ i, |y i| ≤ (d : ℤ))
    (p : I → ℝ) :
    (∫ ξ, ⨅ i, (p i + gridWalk ξ (y i)) ∂gaussIncrLaw (GridEdge K) v) =
      ∫ ξ, ⨅ i, (p i + gridWalk ξ (y i)) ∂gaussIncrLaw (GridEdge d) v := by
  have hd' : |(0 : ℤ)| + (d : ℤ) ≤ K := by simp only [abs_zero, zero_add]; exact_mod_cast hd
  have hm := bm_gaussian_translate 0 hd' v
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable]
  · apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
    apply iInf_congr
    intro i
    rw [← bm_gridWalk_translate 0 hd' ξ (y i) (hy i), zero_add]
    rw [bm_gridWalk_zero, sub_zero]
  · exact (Measurable.iInf fun i => measurable_const.add (measurable_gridWalk
    _)).aestronglyMeasurable

theorem bm_gaussian_rounded_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ {K d j : ℕ} (v : ℝ≥0) (y : Fin j → ℤ),
      (∀ l, |y l| + (d : ℤ) ≤ K) →
      ∃ D : (GridEdge K → ℝ) → ℝ,
        Integrable D (gaussIncrLaw (GridEdge K) v) ∧
        (∀ ξ (l : Fin j) (i : ℤ), |i - y l| ≤ (d : ℤ) →
          |gridWalk ξ i - gridWalk ξ (y l)| ≤ D ξ) ∧
        ∫ ξ, D ξ ∂gaussIncrLaw (GridEdge K) v ≤ C * (j : ℝ) ^ (1 / 8 : ℝ) *
          ((d : ℝ) * v) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hmoment⟩ := exists_integral_gridWalkMax_rpow_le 8 (by norm_num)
  refine ⟨C ^ (1 / 8 : ℝ), by positivity, ?_⟩
  intro K d j v y hy
  let ρ := gaussIncrLaw (GridEdge K) v
  let f (l : Fin j) (ξ : GridEdge K → ℝ) :=
    gridWalkMax d (ξ ∘ bmEdgeTranslate (y l) (hy l)) ^ (8 : ℝ)
  let A (ξ : GridEdge K → ℝ) := ∑ l, f l ξ
  let D (ξ : GridEdge K → ℝ) := (A ξ) ^ (1 / 8 : ℝ)
  have hA₀ (ξ : GridEdge K → ℝ) : 0 ≤ A ξ := Finset.sum_nonneg fun _ _ => by
    dsimp [f]
    exact Real.rpow_nonneg (bm_gridWalkMax_nonneg _ _) _
  have hf (l : Fin j) : Integrable (f l) ρ ∧
      ∫ ξ, f l ξ ∂ρ ≤ C * ((d : ℝ) * v) ^ (4 : ℝ) := by
    have hm := bm_gaussian_translate (y l) (hy l) v
    obtain ⟨hi, hh⟩ := hmoment d d le_rfl v
    refine ⟨hm.integrable_comp hi.aestronglyMeasurable |>.mpr hi, ?_⟩
    change (∫ ξ, (fun ζ => gridWalkMax d ζ ^ (8 : ℝ))
      ((fun z => z ∘ bmEdgeTranslate (y l) (hy l)) ξ) ∂ρ) ≤ _
    rw [← integral_map hm.measurable.aemeasurable
      ((measurable_gridWalkMax d d).pow_const (8 : ℝ)).aestronglyMeasurable, hm.map_eq]
    convert hh using 2; norm_num
  have hA : Integrable A ρ := integrable_finsetSum _ fun l _ => (hf l).1
  have hD₀ (ξ : GridEdge K → ℝ) : 0 ≤ D ξ := Real.rpow_nonneg (hA₀ ξ) _
  have hDA (ξ : GridEdge K → ℝ) : D ξ ^ (8 : ℝ) = A ξ := by
    dsimp [D]
    rw [← Real.rpow_mul (hA₀ ξ)]
    norm_num
  have hD : Integrable D ρ := by
    refine (integrable_const 1 |>.add hA).mono' (hA.aemeasurable.pow_const _).aestronglyMeasurable
      ?_
    apply ae_of_all
    intro ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (hD₀ ξ)]
    change D ξ ≤ 1 + A ξ
    by_cases h : A ξ ≤ 1
    · exact (Real.rpow_le_one (hA₀ ξ) h (by norm_num)).trans (by linarith only [hA₀ ξ])
    · have h' := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h)
          (by norm_num : (1 / 8 : ℝ) ≤ 1)
      exact h'.trans (by rw [Real.rpow_one]; linarith)
  refine ⟨D, hD, ?_, ?_⟩
  · intro ξ l i hi
    have hwalk := bm_gridWalk_translate (y l) (hy l) ξ (i - y l) hi
    rw [show y l + (i - y l) = i by omega] at hwalk
    rw [hwalk]
    apply (bm_abs_gridWalk_le _ _ hi).trans
    apply (Real.rpow_le_rpow_iff (bm_gridWalkMax_nonneg _ _) (hD₀ ξ) (by norm_num : 0 < (8 : ℝ))).mp
    rw [hDA]
    change f l ξ ≤ ∑ m, f m ξ
    exact Finset.single_le_sum (fun m _ => Real.rpow_nonneg (bm_gridWalkMax_nonneg d (ξ ∘
      bmEdgeTranslate (y m) (hy m))) _) (Finset.mem_univ l)
  · have hJ := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 8)).map_integral_le
      (μ := ρ) (f := D) (by
        apply Continuous.continuousOn
        exact Real.continuous_rpow_const (by norm_num)) isClosed_Ici (ae_of_all _ hD₀) hD
      (show Integrable (fun ξ => D ξ ^ (8 : ℝ)) ρ by simpa only [hDA] using hA)
    have hsum : ∫ ξ, A ξ ∂ρ ≤ (j : ℝ) * (C * ((d : ℝ) * v) ^ (4 : ℝ)) := by
      rw [integral_finsetSum Finset.univ (fun l _ => (hf l).1)]
      exact (Finset.sum_le_sum (fun l _ => (hf l).2)).trans_eq (by simp)
    rw [show C ^ (1 / 8 : ℝ) * (j : ℝ) ^ (1 / 8 : ℝ) * ((d : ℝ) * v) ^ (1 / 2 : ℝ) =
        ((j : ℝ) * (C * ((d : ℝ) * v) ^ (4 : ℝ))) ^ (1 / 8 : ℝ) by
      rw [Real.mul_rpow (x := (j : ℝ)) (by positivity) (by positivity),
        Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (by positivity)]
      ring_nf]
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (integral_nonneg hD₀) (by positivity)
      (by norm_num : (0 : ℝ) < 8)).mpr
    simp only [hDA] at hJ
    exact hJ.trans hsum

theorem bm_integrable_gridWalk {K : ℕ} (v : ℝ≥0) (i : ℤ) (hi : |i| ≤ (K : ℤ)) :
    Integrable (fun ξ : GridEdge K → ℝ => gridWalk ξ i) (gaussIncrLaw (GridEdge K) v) := by
  obtain ⟨_, _, h⟩ := exists_integral_gridWalkMax_rpow_le 1 le_rfl
  have hh := (h K K le_rfl v).1
  simp only [Real.rpow_one] at hh
  exact hh.mono' (measurable_gridWalk i).aestronglyMeasurable
    (ae_of_all _ fun ξ => by simpa only [Real.norm_eq_abs] using bm_abs_gridWalk_le ξ i hi)

theorem bm_gaussian_window_tail {K : ℕ} (hK : 1 ≤ K) {W C : ℝ}
    (hW : 1 ≤ W) (hC : 0 < C) (v : ℝ≥0) (hv : (v : ℝ) ≤ 2 * C / W)
    (w z : ℝ) (hw : 1 ≤ w) (hz : 1 ≤ z) :
    gaussIncrLaw (GridEdge K) v {ξ | ∃ i : ℤ, |(i : ℝ)| ≤ w * W ∧
        z * Real.sqrt w < |gridWalk ξ i|}
      ≤ ENNReal.ofReal (4 * Real.exp (-(1 / (8 * C) * z ^ (2 : ℝ)))) := by
  let k := min K ⌈w * W⌉₊
  have hW₀ := zero_lt_one.trans_le hW
  have hw₀ := zero_lt_one.trans_le hw
  have hwW : 1 ≤ w * W := one_le_mul_of_one_le_of_one_le hw hW
  have hk : 1 ≤ k := le_min hK (Nat.one_le_ceil_iff.mpr (by positivity))
  have hkK : k ≤ K := min_le_left _ _
  have hkW : (k : ℝ) ≤ 2 * (w * W) := calc
    _ ≤ ((⌈w * W⌉₊ : ℕ) : ℝ) := by exact_mod_cast min_le_right K ⌈w * W⌉₊
    _ ≤ w * W + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ w * W)).le
    _ ≤ _ := by linarith only [hwW]
  have hsub : {ξ : GridEdge K → ℝ | ∃ i : ℤ, |(i : ℝ)| ≤ w * W ∧
      z * Real.sqrt w < |gridWalk ξ i|} ⊆ {ξ | z * Real.sqrt w < gridWalkMax k ξ} := by
    rintro ξ ⟨i, hi, hξ⟩
    let j := max (-(K : ℤ)) (min (K : ℤ) i)
    have hji : |j| ≤ (k : ℤ) := by
      have hh : |i| ≤ (⌈w * W⌉₊ : ℤ) := by exact_mod_cast hi.trans (Nat.le_ceil _)
      have := abs_le.mp hh
      dsimp [j, k]
      rw [Nat.cast_min]
      exact abs_le.mpr ⟨neg_le.mpr (le_min (by omega) (by omega)), le_min (by omega) (by omega)⟩
    have hg : gridWalk ξ i = gridWalk ξ j := by
      unfold gridWalk
      apply Finset.sum_congr rfl
      intro l _
      have hl := Finset.mem_Ico.mp l.property
      congr 1
      unfold gridCoeff
      dsimp [j]
      split_ifs <;> first | omega | rfl
    exact hξ.trans_le (hg ▸ bm_abs_gridWalk_le ξ j hji)
  refine (measure_mono hsub).trans ?_
  by_cases hv₀ : v = 0
  · subst v
    obtain ⟨D, _, hD⟩ := exists_integral_gridWalkMax_rpow_le 1 le_rfl
    obtain ⟨hi, hI⟩ := hD K k hkK 0
    have hI₀ : (∫ ξ, gridWalkMax k ξ ∂gaussIncrLaw (GridEdge K) 0) = 0 := by
      simp only [Real.rpow_one, NNReal.coe_zero, mul_zero,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hI
      exact le_antisymm (hI) (integral_nonneg (bm_gridWalkMax_nonneg k))
    have hae := (integral_eq_zero_iff_of_nonneg (bm_gridWalkMax_nonneg k)
      (by simpa only [Real.rpow_one] using hi)).mp hI₀
    have hh : gaussIncrLaw (GridEdge K) 0 {ξ | z * Real.sqrt w < gridWalkMax k ξ} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae)
      intro ξ hξ he
      change z * Real.sqrt w < gridWalkMax k ξ at hξ
      change gridWalkMax k ξ = 0 at he
      rw [he] at hξ
      exact (not_lt_of_ge (by positivity)) hξ
    rw [hh]
    exact zero_le
  · have hs : {ξ : GridEdge K → ℝ | z * Real.sqrt w < gridWalkMax k ξ} ⊆
        {ξ | z * Real.sqrt w ≤ gridWalkMax k ξ} := by
      intro ξ hξ
      exact le_of_lt (show z * Real.sqrt w < gridWalkMax k ξ from hξ)
    refine (measure_mono hs).trans
      ((gaussIncrLaw_gridWalkMax_ge_le K k hk hkK v hv₀ (z * Real.sqrt w) (by positivity)).trans ?_)
    apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by
      norm_num))
    have hvpos : 0 < (v : ℝ) := by exact_mod_cast pos_of_ne_zero hv₀
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
    have hden : 2 * (k : ℝ) * (v : ℝ) ≤ 8 * C * w := by
      calc
        _ ≤ 2 * (2 * (w * W)) * (2 * C / W) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hkW (by norm_num)) hv hvpos.le (by positivity)
        _ = _ := by field_simp; ring
    rw [neg_div, neg_le_neg_iff, mul_pow, Real.sq_sqrt hw₀.le]
    rw [show z ^ (2 : ℝ) = z ^ (2 : ℕ) by norm_num]
    calc
      _ = (z ^ 2 * w) / (8 * C * w) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden

theorem bm_integral_gaussian_rescale {I : Type*} [Finite I]
    (K : ℕ) {Q κ : ℝ} (hQ : 0 < Q) (hκ : 0 ≤ κ) (y : I → ℤ) (p : I → ℝ) :
    (∫ ξ, ⨅ i, (p i + gridWalk ξ (y i)) ∂gaussIncrLaw (GridEdge K)
      (Real.toNNReal (2 * κ / Q ^ 2))) =
      (∫ ξ, ⨅ i, (Q * p i + gridWalk ξ (y i)) ∂gaussIncrLaw (GridEdge K)
        (Real.toNNReal (2 * κ))) / Q := by
  let v := Real.toNNReal (2 * κ)
  have he : Real.toNNReal (2 * κ / Q ^ 2) = Real.toNNReal (Q⁻¹ ^ 2) * v := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (sq_nonneg _)]
    rw [show ((v : ℝ≥0) : ℝ) = 2 * κ from Real.coe_toNNReal _ (by positivity)]
    field_simp
  rw [he, ← gaussIncrLaw_map_smul]
  have hm : Measurable (fun ξ : GridEdge K → ℝ => ⨅ i, (p i + gridWalk ξ (y i))) :=
    Measurable.iInf fun i => measurable_const.add (measurable_gridWalk (y i))
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  rw [← integral_div]
  apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
  rw [div_eq_mul_inv, Real.iInf_mul_of_nonneg (inv_nonneg.mpr hQ.le)]
  apply iInf_congr
  intro i
  rw [gridWalk_smul]
  field_simp

end FPPCurvature
