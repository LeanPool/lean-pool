/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.WeakVarianceCore
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Weak variance of families under a measure -/

@[expose] public section
namespace FourierBank

noncomputable section
open scoped BigOperators

/-- The finite weighted pointwise mean of a family of real-valued masks. -/
def weightedMaskMean {X τ : Type*} [Fintype τ] (p : τ → ℝ) (w : τ → X → ℝ) (x : X) : ℝ :=
  ∑ t, p t * w t x

/-- The weighted pointwise mean of measurable masks is measurable. -/
theorem weightedMaskMean_measurable {X τ : Type*} [Fintype τ] [MeasurableSpace X]
    (p : τ → ℝ) (w : τ → X → ℝ) (hw : ∀ t, Measurable (w t)) :
    Measurable (weightedMaskMean p w) :=
  Finset.measurable_sum _ (fun t _ => measurable_const.mul (hw t))

/-- Nonnegative weights of sum one preserve the unit interval. -/
theorem weightedMaskMean_bounds {X τ : Type*} [Fintype τ] (p : τ → ℝ) (w : τ → X → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hw : ∀ t x, 0 ≤ w t x) (hw1 : ∀ t x, w t x ≤ 1) (x : X) :
    0 ≤ weightedMaskMean p w x ∧ weightedMaskMean p w x ≤ 1 := by
  unfold weightedMaskMean
  refine ⟨Finset.sum_nonneg (fun t _ => mul_nonneg (hp t) (hw t x)), ?_⟩
  rw [← hp1]
  exact Finset.sum_le_sum (fun t _ => by
    simpa using mul_le_mul_of_nonneg_left (hw1 t x) (hp t))

namespace WeakMeasureCore
open scoped BigOperators
open MeasureTheory WeakVarianceCore
variable {X τ : Type*} [MeasurableSpace X] [Fintype τ]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The bilinear pairing `∫ h x * z x ∂μ`. -/
def mlin (h z : X → ℂ) : ℂ := ∫ x, h x * z x ∂μ

/-- Every test bounded by one has `p`-averaged squared pairing with the centered family at most `V`.
-/
def mweak (p : τ → ℝ) (a : τ → X → ℂ) (V : ℝ) : Prop :=
  ∀ h : X → ℂ, Measurable h → (∀ x, ‖h x‖ ≤ 1) →
    ∑ t, p t * ‖mlin μ h (fun x => a t x - vecMean p a x)‖^2 ≤ V

private theorem bounded_integrable {f : X → ℂ} (hf : Measurable f)
    (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f μ := by
  exact (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- A finite weighted mean of measurable complex functions is measurable. -/
theorem vecMean_measurable (p : τ → ℝ) (a : τ → X → ℂ)
    (ha : ∀ t, Measurable (a t)) : Measurable (vecMean p a) := by
  unfold vecMean cmean
  exact Finset.measurable_sum _ (fun t _ => measurable_const.mul (ha t))

omit [MeasurableSpace X] in
/-- Variance across the family at a fixed point. -/
def pointwiseVariance (p : τ → ℝ) (a : τ → X → ℂ) (x : X) : ℝ :=
  variance p (fun t => a t x)

omit [MeasurableSpace X] in
theorem pointwiseVariance_nonneg (p : τ → ℝ) (a : τ → X → ℂ) (hp : ∀ t, 0 ≤ p t) (x : X) :
    0≤pointwiseVariance p a x :=
  Finset.sum_nonneg (fun t _=>mul_nonneg (hp t) (Complex.normSq_nonneg _))

omit [MeasurableSpace X] in
theorem pointwiseVariance_le_one (p : τ → ℝ) (a : τ → X → ℂ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (ha : ∀ t x, ‖a t x‖ ≤ 1) (x : X) :
    pointwiseVariance p a x≤1 := by
  unfold pointwiseVariance
  rw [variance_second_moment _ _ hp1]
  have H : ∑ t,p t*Complex.normSq (a t x)≤1:=by
    calc
      _ ≤ ∑ t,p t*1 := Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left
        (by rw [Complex.normSq_eq_norm_sq]; nlinarith [ha t x,norm_nonneg (a t x)]) (hp t))
      _ = _ := by simp [hp1]
  linarith [Complex.normSq_nonneg (cmean p (fun t=>a t x))]

/-- The pointwise variance of a measurable family is measurable for any weights. -/
theorem pointwiseVariance_measurable (p : τ → ℝ) (a : τ → X → ℂ) (ha : ∀ t, Measurable (a t)) :
    Measurable (pointwiseVariance p a) := by
  unfold pointwiseVariance variance
  apply Finset.measurable_sum
  intro t _
  exact measurable_const.mul
    (Complex.continuous_normSq.measurable.comp ((ha t).sub (vecMean_measurable p a ha)))

private theorem residual_measurable (p : τ → ℝ) (a : τ → X → ℂ)
    (ha : ∀ t, Measurable (a t)) (y : X) :
    Measurable (fun x => covResidual p a x y) := by
  unfold covResidual cmean
  exact Finset.measurable_sum _ (fun t _ =>
    measurable_const.mul (((ha t).sub (vecMean_measurable p a ha)).mul_const _))

/-- The conjugate phase `conj z / ‖z‖`, set to zero at `z = 0`. -/
def phasePolar (z : ℂ) : ℂ := if z = 0 then 0 else (starRingEnd ℂ) z / (‖z‖ : ℂ)

theorem phasePolar_norm (z : ℂ) : ‖phasePolar z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [phasePolar, hz]
  · rw [phasePolar, ite_eq_right hz, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

theorem phasePolar_mul (z : ℂ) : phasePolar z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [phasePolar, hz]
  · rw [phasePolar, ite_eq_right hz]
    have hnorm : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    calc
      (starRingEnd ℂ) z / (‖z‖ : ℂ) * z =
          z * (starRingEnd ℂ) z / (‖z‖ : ℂ) := by ring
      _ = (‖z‖ : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        field_simp

theorem phasePolar_measurable : Measurable phasePolar := by
  unfold phasePolar
  apply Measurable.ite (measurableSet_eq : MeasurableSet {x : ℂ | x = 0}) measurable_const
  exact Complex.continuous_conj.measurable.div (Complex.measurable_ofReal.comp measurable_norm)

theorem mlin_residual_swap (h : X → ℂ) (p : τ → ℝ) (a : τ → X → ℂ)
    (hhm : Measurable h) (hh : ∀ x, ‖h x‖ ≤ 1)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (y : X) :
    mlin μ h (fun x => covResidual p a x y) =
      ∑ t, (p t : ℂ) * mlin μ h (fun x => a t x - vecMean p a x) *
        (starRingEnd ℂ) (a t y) := by
  have hInt (t : τ) : Integrable (fun x => h x * (a t x - vecMean p a x)) μ := by
    apply bounded_integrable μ (hhm.mul ((ham t).sub (vecMean_measurable p a ham))) 2
    intro x
    change ‖h x * (a t x - vecMean p a x)‖ ≤ 2
    rw [norm_mul]
    have h2 : ‖a t x - vecMean p a x‖ ≤ 2 := by
      exact (norm_sub_le _ _).trans (by linarith [ha t x, vecMean_bound p a hp hp1 ha x])
    nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (h x)), hh x]
  let c : τ → ℂ := fun t => (p t : ℂ) * (starRingEnd ℂ) (a t y)
  have hrew : (fun x => h x * covResidual p a x y) =
      fun x => ∑ t, c t * (h x * (a t x - vecMean p a x)) := by
    funext x
    simp only [covResidual, cmean, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    unfold c
    ring
  unfold mlin
  rw [hrew, integral_finsetSum _ (fun t _ => (hInt t).const_mul (c t))]
  apply Finset.sum_congr rfl
  intro t _
  rw [integral_const_mul]
  unfold c
  ring

theorem measure_polar_column (p : τ → ℝ) (a : τ → X → ℂ)
    (V : ℝ) (hV0 : 0 ≤ V)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hV : mweak μ p a V) (y : X) :
    (∫ x, ‖covResidual p a x y‖ ∂μ) ≤ Real.sqrt V := by
  let h : X → ℂ := fun x => phasePolar (covResidual p a x y)
  let Z : τ → ℂ := fun t => mlin μ h (fun x => a t x - vecMean p a x)
  have hhm : Measurable h := phasePolar_measurable.comp (residual_measurable p a ham y)
  have hh : ∀ x, ‖h x‖ ≤ 1 := fun x => phasePolar_norm _
  have he : mlin μ h (fun x => covResidual p a x y) =
      ((∫ x, ‖covResidual p a x y‖ ∂μ):ℝ) := by
    unfold mlin
    simp only [h, phasePolar_mul]
    exact integral_ofReal
  have hnon : 0 ≤ ∫ x, ‖covResidual p a x y‖ ∂μ :=
    integral_nonneg (fun _ => norm_nonneg _)
  have hx2 : ∑ t, p t * ‖Z t‖^2 ≤ V := hV h hhm hh
  have hx1 := weighted_first_from_second p (fun t => ‖Z t‖) V hp hp1
    (fun t => norm_nonneg _) hV0 hx2
  calc
    (∫ x, ‖covResidual p a x y‖ ∂μ) =
        ‖mlin μ h (fun x => covResidual p a x y)‖ := by
          rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
    _ = ‖∑ t, (p t : ℂ) * Z t * (starRingEnd ℂ) (a t y)‖ := by
      rw [mlin_residual_swap μ h p a hhm hh ham ha hp hp1]
    _ ≤ ∑ t, ‖(p t : ℂ) * Z t * (starRingEnd ℂ) (a t y)‖ := norm_sum_le _ _
    _ ≤ ∑ t, p t * ‖Z t‖ := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hp t)]
      simpa using mul_le_mul_of_nonneg_left (ha t y)
        (mul_nonneg (hp t) (norm_nonneg (Z t)))
    _ ≤ Real.sqrt V := hx1

omit [MeasurableSpace X] in
theorem measure_covResidual_bound (p : τ → ℝ) (a : τ → X → ℂ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ha : ∀ t x, ‖a t x‖ ≤ 1) (x y : X) :
    ‖covResidual p a x y‖ ≤ 2 := by
  unfold covResidual cmean
  calc
    ‖∑ t, (p t : ℂ) * ((a t x - vecMean p a x) * (starRingEnd ℂ) (a t y))‖
      ≤ ∑ t, ‖(p t : ℂ) * ((a t x - vecMean p a x) * (starRingEnd ℂ) (a t y))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t, p t * 2 := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hp t)]
      have h2 : ‖a t x - vecMean p a x‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [ha t x, vecMean_bound p a hp hp1 ha x])
      apply mul_le_mul_of_nonneg_left _ (hp t)
      calc
        _ ≤ ‖a t x - vecMean p a x‖ * 1 :=
          mul_le_mul_of_nonneg_left (ha t y) (norm_nonneg _)
        _ ≤ 2 := by simpa using h2
    _ = 2 := by rw [← Finset.sum_mul, hp1, one_mul]

theorem measurable_covResidual_pair (p : τ → ℝ) (a : τ → X → ℂ)
    (ham : ∀ t, Measurable (a t)) :
    Measurable (fun xy : X × X => covResidual p a xy.1 xy.2) := by
  unfold covResidual cmean
  exact Finset.measurable_sum _ (fun t _ => measurable_const.mul
    ((((ham t).sub (vecMean_measurable p a ham)).comp measurable_fst).mul
     (Complex.continuous_conj.measurable.comp ((ham t).comp measurable_snd))))

theorem measure_polar_pair (p : τ → ℝ) (a : τ → X → ℂ) (κ M : ℝ)
    (hκ : 0 ≤ κ) (hM : μ.real Set.univ ≤ M)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hV : mweak μ p a (κ ^ 2)) :
    (∫ xy : X × X, ‖covResidual p a xy.1 xy.2‖ ∂μ.prod μ) ≤ M * κ := by
  have hI : Integrable (fun xy : X × X => ‖covResidual p a xy.1 xy.2‖) (μ.prod μ) := by
    apply (integrable_const (2:ℝ)).mono'
        (measurable_covResidual_pair p a ham).norm.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun xy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact measure_covResidual_bound p a hp hp1 ha xy.1 xy.2)
  have houter : Integrable (fun y : X => ∫ x : X, ‖covResidual p a x y‖ ∂μ) μ :=
      hI.integral_prod_right
  rw [integral_prod_symm _ hI]
  calc
    (∫ y : X, ∫ x : X, ‖covResidual p a x y‖ ∂μ ∂μ) ≤ (∫ _ : X, κ ∂μ) := by
      apply integral_mono houter (integrable_const κ)
      intro y
      exact (measure_polar_column μ p a (κ^2) (sq_nonneg _) hp hp1 ham ha hV y).trans
        (Real.sqrt_sq hκ).le
    _ = μ.real Set.univ * κ := by simp [integral_const, smul_eq_mul]
    _ ≤ M*κ := mul_le_mul_of_nonneg_right hM hκ

section Linear
variable {σ : Type*} [Fintype σ]
/-- Linearity of the pairing in a finite weighted mean, for a bounded measurable test. -/
theorem bounded_mlin_mean (h : X → ℂ) (p : τ → ℝ) (a : τ → X → ℂ)
    (hhm : Measurable h) (C : ℝ) (hh : ∀ x, ‖h x‖ ≤ C)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    mlin μ h (vecMean p a) = cmean p (fun t => mlin μ h (a t)) := by
  have hInt (t : τ) : Integrable (fun x => h x*a t x) μ :=
    bounded_integrable μ (hhm.mul (ham t)) C (fun x => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (ha t x) (norm_nonneg _)).trans (by simpa using hh x))
  unfold mlin cmean
  have he : (fun x => h x * vecMean p a x) =
      fun x => ∑ t, (p t:ℂ) * (h x * a t x) := by
    funext x
    simp only [vecMean, cmean, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [he, integral_finsetSum _ (fun t _ => (hInt t).const_mul _)]
  simp only [integral_const_mul]

theorem mlin_mean (h : X → ℂ) (p : τ → ℝ) (a : τ → X → ℂ)
    (hhm : Measurable h) (hh : ∀ x, ‖h x‖ ≤ 1)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    mlin μ h (vecMean p a) = cmean p (fun t => mlin μ h (a t)) :=
  bounded_mlin_mean μ h p a hhm 1 hh ham ha

theorem mlin_centered (h : X → ℂ) (p : τ → ℝ) (a : τ → X → ℂ)
    (hhm : Measurable h) (hh : ∀ x, ‖h x‖ ≤ 1)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) (t : τ) :
    mlin μ h (fun x => a t x - vecMean p a x) =
      mlin μ h (a t) - cmean p (fun r => mlin μ h (a r)) := by
  rw [← mlin_mean μ h p a hhm hh ham ha]
  have hI : Integrable (fun x => h x*a t x) μ :=
    bounded_integrable μ (hhm.mul (ham t)) 1 (fun x => bounded_test_mul h (a t) hh (ha t) x)
  have hJ : Integrable (fun x => h x*vecMean p a x) μ :=
    bounded_integrable μ (hhm.mul (vecMean_measurable p a ham)) 1
      (fun x => bounded_test_mul h (vecMean p a) hh (vecMean_bound p a hp hp1 ha) x)
  unfold mlin
  simp only [mul_sub]
  exact integral_sub hI hJ

theorem mweak_iff_variance (p : τ → ℝ) (a : τ → X → ℂ) (V : ℝ)
    (ham : ∀ t, Measurable (a t)) (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) :
    mweak μ p a V ↔ ∀ h : X → ℂ, Measurable h → (∀ x, ‖h x‖ ≤ 1) →
      variance p (fun t => mlin μ h (a t)) ≤ V := by
  unfold mweak
  constructor <;> intro hyp h hhm hh <;> specialize hyp h hhm hh
  · unfold variance
    simp only [Complex.normSq_eq_norm_sq]
    simpa only [mlin_centered μ h p a hhm hh ham ha hp hp1] using hyp
  · unfold variance at hyp
    simp only [Complex.normSq_eq_norm_sq] at hyp
    simpa only [mlin_centered μ h p a hhm hh ham ha hp hp1] using hyp

theorem mweak_product (p : τ → ℝ) (q : σ → ℝ) (a : τ → X → ℂ)
    (b : σ → X → ℂ) (V W : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (ham : ∀ t, Measurable (a t)) (hbm : ∀ s, Measurable (b s))
    (ha : ∀ t x, ‖a t x‖ ≤ 1) (hb : ∀ s x, ‖b s x‖ ≤ 1)
    (hV : mweak μ p a V) (hW : mweak μ q b W) :
    mweak μ (joint q (fun _ => p)) (fun st x => a st.2 x * b st.1 x) (V+W) := by
  have hprodM : ∀ st : σ × τ, Measurable (fun x => a st.2 x*b st.1 x) :=
    fun st => (ham st.2).mul (hbm st.1)
  have hprodB : ∀ (st : σ × τ) x, ‖a st.2 x*b st.1 x‖ ≤ 1 :=
    fun st x => bounded_test_mul (a st.2) (b st.1) (ha st.2) (hb st.1) x
  have hj0 : ∀ st, 0 ≤ joint q (fun _ => p) st := fun st => mul_nonneg (hq st.1) (hp st.2)
  have hj1 : ∑ st, joint q (fun _ => p) st = 1 := by
    simp [joint, Fintype.sum_prod_type, ← Finset.mul_sum, hp1, hq1]
  apply (mweak_iff_variance μ _ _ _ hprodM hprodB hj0 hj1).2
  intro h hhm hh
  let Z : σ → τ → ℂ := fun s t => mlin μ h (fun x => a t x*b s x)
  change variance (joint q (fun _ => p)) (fun st => Z st.1 st.2) ≤ V+W
  rw [variance_mixture_identity q (fun _ => p) Z hq1 (fun _ => hp1)]
  have hinner (s : σ) : variance p (Z s) ≤ V := by
    have heq : Z s = fun t => mlin μ (fun x => h x*b s x) (a t) := by
      funext t
      unfold Z mlin
      congr 1
      funext x
      ring
    rw [heq]
    exact (mweak_iff_variance μ p a V ham ha hp hp1).1 hV _ (hhm.mul (hbm s))
      (bounded_test_mul h (b s) hh (hb s))
  have houter : variance q (fun s => cmean p (Z s)) ≤ W := by
    have heq : (fun s => cmean p (Z s)) =
        fun s => mlin μ (fun x => h x*vecMean p a x) (b s) := by
      funext s
      have he : Z s = fun t => mlin μ (fun x => h x*b s x) (a t) := by
        funext t
        unfold Z mlin
        congr 1
        funext x
        ring
      rw [he, ← mlin_mean μ (fun x => h x*b s x) p a (hhm.mul (hbm s))
          (bounded_test_mul h (b s) hh (hb s)) ham ha]
      unfold mlin
      congr 1
      funext x
      ring
    rw [heq]
    exact (mweak_iff_variance μ q b W hbm hb hq hq1).1 hW _
      (hhm.mul (vecMean_measurable p a ham)) (bounded_test_mul h (vecMean p a) hh
        (vecMean_bound p a hp hp1 ha))
  have hsum : (∑ s, q s * variance p (Z s)) ≤ V := by
    calc
      _ ≤ ∑ s, q s * V := Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left (hinner s) (hq s))
      _ = V := by rw [← Finset.sum_mul, hq1, one_mul]
  exact add_le_add hsum houter

theorem mweak_mixture (q : σ → ℝ) (p : σ → τ → ℝ)
    (a : σ → τ → X → ℂ) (V W : ℝ)
    (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1)
    (hp : ∀ s t, 0 ≤ p s t) (hp1 : ∀ s, ∑ t, p s t = 1)
    (ham : ∀ s t, Measurable (a s t)) (ha : ∀ s t x, ‖a s t x‖ ≤ 1)
    (hV : ∀ s, mweak μ (p s) (a s) V)
    (hW : mweak μ q (fun s => vecMean (p s) (a s)) W) :
    mweak μ (joint q p) (fun st x => a st.1 st.2 x) (V+W) := by
  have hj0 : ∀ st, 0 ≤ joint q p st := fun st => mul_nonneg (hq st.1) (hp st.1 st.2)
  have hj1 : ∑ st, joint q p st = 1 := by
    simp [joint, Fintype.sum_prod_type, ← Finset.mul_sum, hp1, hq1]
  apply (mweak_iff_variance μ _ _ _ (fun st => ham st.1 st.2)
    (fun st => ha st.1 st.2) hj0 hj1).2
  intro h hhm hh
  let Z : σ → τ → ℂ := fun s t => mlin μ h (a s t)
  change variance (joint q p) (fun st => Z st.1 st.2) ≤ V+W
  rw [variance_mixture_identity q p Z hq1 hp1]
  have hi : (∑ s, q s * variance (p s) (Z s)) ≤ V := by
    calc
      _ ≤ ∑ s, q s * V := Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left
          ((mweak_iff_variance μ (p s) (a s) V (ham s) (ha s) (hp s) (hp1 s)).1
            (hV s) h hhm hh) (hq s))
      _ = V := by rw [← Finset.sum_mul, hq1, one_mul]
  have ho : variance q (fun s => cmean (p s) (Z s)) ≤ W := by
    have he : (fun s => cmean (p s) (Z s)) = fun s => mlin μ h (vecMean (p s) (a s)) := by
      funext s
      exact (mlin_mean μ h (p s) (a s) hhm hh (ham s) (ha s)).symm
    rw [he]
    exact (mweak_iff_variance μ q _ W (fun s => vecMean_measurable (p s) (a s) (ham s))
      (fun s x => vecMean_bound (p s) (a s) (hp s) (hp1 s) (ha s) x) hq hq1).1 hW h hhm hh
  exact add_le_add hi ho

end Linear
end WeakMeasureCore


end
end FourierBank
