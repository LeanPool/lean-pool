/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Tactic

/-! Real Laplace uniqueness via polynomial moments on the unit interval. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped BigOperators

namespace C187.PassB

private theorem eqOn_zero_of_exp_moments {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioi 0))
    (hgInt : IntegrableOn g (Ioi 0))
    (hmom : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), g t * (Real.exp (-t)) ^ n) = 0) :
    EqOn g 0 (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let z : ℝ → ℝ := fun t => Real.exp (-(max t 0))
  have hgz : Integrable g μ := hgInt
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hzmem (t : ℝ) : z t ∈ Icc 0 1 :=
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right t 0))⟩
  have hzexp (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : z t = Real.exp (-t) := by
    change Real.exp (-(max t 0)) = Real.exp (-t)
    rw [max_eq_left ht.le]
  have hsupport : ∀ᵐ t ∂μ, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hpowInt (n : ℕ) : Integrable (fun t => g t * z t ^ n) μ := by
    refine hgz.mul_bdd (c := 1) (hz.pow n).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hzmem t).1 n)]
    exact pow_le_one₀ (hzmem t).1 (hzmem t).2
  have hzmom (n : ℕ) : (∫ t, g t * z t ^ n ∂μ) = 0 := by
    apply Eq.trans _ (hmom n)
    apply integral_congr_ae
    filter_upwards [hsupport] with t ht
    rw [hzexp t ht]
  have hpoly (p : Polynomial ℝ) : (∫ t, g t * p.eval (z t) ∂μ) = 0 := by
    calc
      _ = ∫ t, ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * (g t * z t ^ n) ∂μ := by
        apply integral_congr_ae
        refine ae_of_all _ fun t => ?_
        change g t * p.eval (z t) =
          ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * (g t * z t ^ n)
        rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ n ∈ Finset.range (p.natDegree + 1), ∫ t, p.coeff n * (g t * z t ^ n) ∂μ :=
        integral_finsetSum _ (fun n _ => (hpowInt n).const_mul _)
      _ = 0 := by simp [integral_const_mul, hzmom]
  have htestInt (φ : ℝ → ℝ) (hφ : Continuous φ) :
      Integrable (fun t => g t * φ (z t)) μ := by
    obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image
      hφ.norm.continuousOn
    refine hgz.mul_bdd (c := B) (hφ.comp hz).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    exact hB ⟨z t, hzmem t, rfl⟩
  have htest (φ : ℝ → ℝ) (hφ : Continuous φ) :
      (∫ t, g t * φ (z t) ∂μ) = 0 := by
    by_contra hne
    let m : ℝ := |∫ t, g t * φ (z t) ∂μ|
    let B : ℝ := ∫ t, ‖g t‖ ∂μ
    have hm : 0 < m := abs_pos.mpr hne
    have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
    let ε := m / (B + 1)
    have hε : 0 < ε := div_pos hm (by linarith)
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ.continuousOn ε hε
    have hdiffInt := htestInt (fun x => φ x - p.eval x) (hφ.sub p.continuous)
    have hdiff :
        (∫ t, g t * (φ (z t) - p.eval (z t)) ∂μ) = ∫ t, g t * φ (z t) ∂μ := by
      simp_rw [mul_sub, integral_sub (htestInt φ hφ) (htestInt _ p.continuous), hpoly, sub_zero]
    have hle : m ≤ ε * B := calc
      m = ‖∫ t, g t * (φ (z t) - p.eval (z t)) ∂μ‖ := by rw [hdiff, Real.norm_eq_abs]
      _ ≤ ∫ t, ‖g t * (φ (z t) - p.eval (z t))‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t, ε * ‖g t‖ ∂μ := by
        apply integral_mono hdiffInt.norm (hgz.norm.const_mul ε)
        intro t
        change ‖g t * (φ (z t) - p.eval (z t))‖ ≤ ε * ‖g t‖
        rw [norm_mul, Real.norm_eq_abs (φ (z t) - p.eval (z t)), abs_sub_comm, mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hp _ (hzmem t)).le (norm_nonneg _)
      _ = ε * B := integral_const_mul _ _
    have hlt : ε * B < m := calc
      _ < ε * (B + 1) := mul_lt_mul_of_pos_left (lt_add_one B) hε
      _ = m := div_mul_cancel₀ m (by linarith)
    exact (not_lt_of_ge hle) hlt
  intro t₀ ht₀
  have ht₀pos : 0 < t₀ := ht₀
  let c := Real.exp (-(t₀ + 1))
  let b := Real.exp (-(t₀ / 2))
  let r : ℝ → ℝ := fun x => -(Real.log (min b (max x c)))
  let χ : ℝ → ℝ := fun x => max (x - c) 0 * max (b - x) 0
  have hc : 0 < c := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrarg (x : ℝ) : 0 < min b (max x c) :=
    lt_min hb (hc.trans_le (le_max_right x c))
  have hrc : Continuous r := by
    change Continuous (fun x : ℝ => -(Real.log (min b (max x c))))
    exact ((show Continuous (fun x : ℝ => min b (max x c)) by fun_prop).log
      (fun x => (hrarg x).ne')).neg
  have hrmem (x : ℝ) : r x ∈ Ioi (0 : ℝ) :=
    neg_pos.mpr (Real.log_neg (hrarg x) ((min_le_left _ _).trans_lt hb1))
  let φ : ℝ → ℝ := fun x => χ x * g (r x)
  have hχ : Continuous χ := by dsimp [χ]; fun_prop
  have hφ : Continuous φ := hχ.mul (hg.comp_continuous hrc hrmem)
  have hφeval (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      φ (z t) = χ (z t) * g t := by
    by_cases h : c ≤ z t ∧ z t ≤ b
    · have hrt : r (z t) = t := by
        change -(Real.log (min b (max (z t) c))) = t
        rw [max_eq_left h.1, min_eq_right h.2, hzexp t ht, Real.log_exp, neg_neg]
      change χ (z t) * g (r (z t)) = _
      rw [hrt]
    · have hzero : χ (z t) = 0 := by
        by_cases hleft : c ≤ z t
        · have hright : ¬ z t ≤ b := fun hright => h ⟨hleft, hright⟩
          simp [χ, max_eq_right (sub_nonpos.mpr (le_of_not_ge hright))]
        · simp [χ, max_eq_right (sub_nonpos.mpr (le_of_not_ge hleft))]
      simp [φ, hzero]
  have hprod (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      g t * φ (z t) = χ (z t) * (g t) ^ 2 := by rw [hφeval t ht]; ring
  have hχ0 (x : ℝ) : 0 ≤ χ x := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hprodNonneg : 0 ≤ᵐ[μ] fun t => g t * φ (z t) := by
    filter_upwards [hsupport] with t ht
    change 0 ≤ g t * φ (z t)
    rw [hprod t ht]
    exact mul_nonneg (hχ0 _) (sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hprodNonneg (htestInt φ hφ)).mp (htest φ hφ)
  have hprodZero : EqOn (fun t => g t * φ (z t)) (0 : ℝ → ℝ) (Ioi 0) :=
    Measure.eqOn_of_ae_eq (μ := volume) hae
      (hg.mul (hφ.comp hz).continuousOn) continuous_const.continuousOn (by
        rw [isOpen_Ioi.interior_eq]
        exact subset_closure)
  have hc_lt : c < z t₀ := by
    rw [hzexp t₀ ht₀]
    apply Real.exp_lt_exp.mpr
    linarith
  have hb_lt : z t₀ < b := by
    rw [hzexp t₀ ht₀]
    apply Real.exp_lt_exp.mpr
    linarith
  have hcoef : χ (z t₀) ≠ 0 := by
    exact (mul_pos ((sub_pos.mpr hc_lt).trans_le (le_max_left _ _))
      ((sub_pos.mpr hb_lt).trans_le (le_max_left _ _))).ne'
  have hsq := hprodZero ht₀
  change g t₀ * φ (z t₀) = 0 at hsq
  rw [hprod t₀ ht₀] at hsq
  change g t₀ = 0
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hcoef)

/-- Discounted moments determine a continuous function at every positive time. -/
theorem laplace_unique_on_positive_time {f : ℝ → ℝ} {q : ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hInt : IntegrableOn (fun t => Real.exp (-q * t) * f t) (Ioi 0))
    (hzero : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), Real.exp (-(q + n) * t) * f t) = 0) :
    EqOn f 0 (Ioi 0) := by
  let g : ℝ → ℝ := fun t => Real.exp (-q * t) * f t
  have hg : ContinuousOn g (Ioi 0) :=
    (show Continuous (fun t : ℝ => Real.exp (-q * t)) by fun_prop).continuousOn.mul hf
  have hmom (n : ℕ) : (∫ t in Ioi (0 : ℝ), g t * (Real.exp (-t)) ^ n) = 0 := by
    apply Eq.trans _ (hzero n)
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    change Real.exp (-q * t) * f t * Real.exp (-t) ^ n = _
    rw [← Real.exp_natCast_mul, mul_right_comm, ← Real.exp_add]
    congr 2
    ring
  have hgzero := eqOn_zero_of_exp_moments hg hInt hmom
  intro t ht
  have hgt := hgzero ht
  change Real.exp (-q * t) * f t = 0 at hgt
  change f t = 0
  exact (mul_eq_zero.mp hgt).resolve_left (Real.exp_pos _).ne'


/-- A single integrable discount and its integer shifts determine a continuous
function on the closed nonnegative half-line. -/
theorem laplace_unique_of_discounts {f : ℝ → ℝ} {q : ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hInt : IntegrableOn (fun t => Real.exp (-q * t) * f t) (Ici 0))
    (hzero : ∀ n : ℕ, (∫ t in Ici (0 : ℝ), Real.exp (-(q + n) * t) * f t) = 0) :
    EqOn f 0 (Ici 0) := by
  have heq : (volume : Measure ℝ).restrict (Ioi 0) = volume.restrict (Ici 0) :=
    restrict_Ioi_eq_restrict_Ici
  have hInt' : IntegrableOn (fun t => Real.exp (-q * t) * f t) (Ioi 0) := by
    unfold IntegrableOn
    rw [heq]
    exact hInt
  have hp := laplace_unique_on_positive_time (hf.mono Ioi_subset_Ici_self) hInt'
    (fun n => by rw [heq]; exact hzero n)
  exact hp.of_subset_closure hf continuous_const.continuousOn Ioi_subset_Ici_self
    (by rw [closure_Ioi])

end C187.PassB
