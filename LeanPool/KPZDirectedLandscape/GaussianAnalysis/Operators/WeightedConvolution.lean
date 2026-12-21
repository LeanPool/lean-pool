/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Weighted convolution contraction on real L²; [BI-3.1]. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Convolution ENNReal

namespace GaussianAnalysis

private theorem integral_norm_mul_le (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x => ‖f x * g x‖) ∧
      (∫ x, ‖f x * g x‖) ≤ ‖f‖ * ‖g‖ := by
  refine ⟨((Lp.memLp f).integrable_mul (Lp.memLp g)).norm, ?_⟩
  let F := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)
  let G := (Lp.memLp g).norm.toLp (fun x => ‖g x‖)
  have hnorm (h : Lp ℝ 2 (volume : Measure ℝ)) :
      ‖(Lp.memLp h).norm.toLp (fun x => ‖h x‖)‖ = ‖h‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
    exact Lp.aestronglyMeasurable h
  have heq : (∫ x, ‖f x * g x‖) = inner ℝ F G := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp]
      with x hf hg
    change ‖f x * g x‖ = G x * F x
    rw [hf, hg, norm_mul]
    exact mul_comm _ _
  rw [heq]
  exact (real_inner_le_norm F G).trans_eq (by rw [hnorm, hnorm])

/-- Convolution by a nonnegative density of mass one contracts the real L²
norm, for the same input and convolution representative; [BI-3.1]. -/
theorem norm_weighted_convolution_le (k : ℝ → ℝ) (hk : StronglyMeasurable k)
    (hki : Integrable k) (hkn : ∀ v, 0 ≤ k v) (hkm : (∫ v, k v) = 1)
    (f g : Lp ℝ 2 (volume : Measure ℝ))
    (hg : (g : ℝ → ℝ) =ᵐ[volume] k ⋆ (f : ℝ → ℝ)) : ‖g‖ ≤ ‖f‖ := by
  let H : ℝ × ℝ → ℝ := fun p => k p.1 * (f (p.2 - p.1) * g p.2)
  let T (v : ℝ) := Lp.compMeasurePreserving (fun x : ℝ => x - v)
    (measurePreserving_sub_right volume v) f
  have hT (v : ℝ) : (T v : ℝ → ℝ) =ᵐ[volume] fun x => f (x - v) :=
    Lp.coeFn_compMeasurePreserving f _
  have hpair (v : ℝ) : Integrable (fun x => f (x - v) * g x) :=
    ((Lp.memLp f).comp_measurePreserving (measurePreserving_sub_right volume v)).integrable_mul
      (Lp.memLp g)
  -- Cauchy–Schwarz and translation invariance control every spatial section.
  have hbound (v : ℝ) : (∫ x, ‖f (x - v) * g x‖) ≤ ‖f‖ * ‖g‖ := by
    have heq : (∫ x, ‖f (x - v) * g x‖) = ∫ x, ‖T v x * g x‖ :=
      integral_congr_ae (by
        filter_upwards [hT v] with x hx
        rw [hx])
    rw [heq]
    exact (integral_norm_mul_le (T v) g).2.trans_eq (by rw [Lp.norm_compMeasurePreserving])
  have hscalar (v : ℝ) : (∫ x, f (x - v) * g x) ≤ ‖f‖ * ‖g‖ :=
    (Real.le_norm_self _).trans ((norm_integral_le_integral_norm _).trans (hbound v))
  -- Establish absolute product integrability before interchanging the integrals.
  have hm : StronglyMeasurable H :=
    (hk.comp_measurable measurable_fst).mul
      (((Lp.stronglyMeasurable f).comp_measurable (measurable_snd.sub measurable_fst)).mul
        ((Lp.stronglyMeasurable g).comp_measurable measurable_snd))
  have hi : Integrable H (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall (fun v => (hpair v).const_mul (k v)), ?_⟩
    apply Integrable.mono' (hki.norm.mul_const (‖f‖ * ‖g‖))
      hm.norm.integral_prod_right.aestronglyMeasurable
    exact Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      simp only [H, norm_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [norm_mul] using hbound v)
        (norm_nonneg _)
  have houter : Integrable (fun v => k v * ∫ x, f (x - v) * g x) := by
    simpa only [H, integral_const_mul] using hi.integral_prod_left
  -- Pair the convolution with itself, then average the sectionwise bound.
  have hs : ‖g‖ ^ 2 ≤ ‖f‖ * ‖g‖ := by
    calc
      ‖g‖ ^ 2 = ∫ x, g x * g x := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [Real.inner_apply]
      _ = ∫ x, ∫ v, H (v, x) := by
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        conv_lhs => lhs; rw [hx]
        change (∫ v, k v * f (x - v)) * g x = _
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact Eventually.of_forall fun v => mul_assoc _ _ _
      _ = ∫ v, k v * ∫ x, f (x - v) * g x := by
        rw [integral_integral_swap (f := fun x v => H (v, x)) hi.swap]
        simp only [H, integral_const_mul]
      _ ≤ ∫ v, k v * (‖f‖ * ‖g‖) := by
        apply integral_mono_ae houter
          (hki.mul_const (‖f‖ * ‖g‖))
        exact Eventually.of_forall fun v => mul_le_mul_of_nonneg_left
          (hscalar v) (hkn v)
      _ = ‖f‖ * ‖g‖ := by rw [integral_mul_const, hkm, one_mul]
  by_cases hz : ‖g‖ = 0
  · rw [hz]
    exact norm_nonneg _
  · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hz))).mp
      (by simpa only [pow_two] using hs)

end GaussianAnalysis
