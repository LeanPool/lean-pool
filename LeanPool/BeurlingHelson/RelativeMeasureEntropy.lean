/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.RelativeEntropy
public import LeanPool.BeurlingHelson.EntropyMeasureSelection
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Relative deviation and divergence of mixtures -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace RelativeMeasureEntropy
open scoped BigOperators
open MeasureTheory BinaryEntropy RelativeEntropy WeakSelectionCore
variable {X τ : Type*} [MeasurableSpace X] [Fintype τ] [DecidableEq τ]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The `p`-weighted average of the functions `w i` at `x`. -/
def rmean (p : τ → ℝ) (w : τ → X → ℝ) (x : X) : ℝ := weightedMaskMean p w x

/-- The relative deviation `(u - w) / √w`, set to zero when `w = 0`. -/
def dev (u w : ℝ) : ℝ := if w=0 then 0 else (u-w)/Real.sqrt w

/-- The divergence `√w + dev u w / 2 - √u`, the tangent-line gap of the square root at `w`. -/
def divg (u w : ℝ) : ℝ := Real.sqrt w + dev u w/2 - Real.sqrt u

omit [Fintype τ] [DecidableEq τ] in
theorem dev_measurable (u w : X → ℝ) (hu : Measurable u) (hw : Measurable w) :
    Measurable (fun x => dev (u x) (w x)) := by
  unfold dev
  exact (measurable_const.piecewise (measurableSet_eq_fun hw measurable_const)
      ((hu.sub hw).div hw.sqrt))

omit [Fintype τ] [DecidableEq τ] in
theorem divg_measurable (u w : X → ℝ) (hu : Measurable u) (hw : Measurable w) :
    Measurable (fun x => divg (u x) (w x)) :=
  (hw.sqrt.add ((dev_measurable u w hu hw).div_const _)).sub hu.sqrt

omit [Fintype τ] [DecidableEq τ] in
theorem dev_bound (u w q : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hq : 0 < q) (hc : q * u ≤ w) : |dev u w|≤1/q+1 := by
  by_cases hz : w=0
  · have hbound : 0≤1/q+1 := by positivity
    simpa [dev,hz] using hbound
  · have hw0 : 0<w := lt_of_le_of_ne hw (Ne.symm hz)
    have hs : 0<Real.sqrt w := Real.sqrt_pos.2 hw0
    have hs1 : Real.sqrt w≤1 := (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith⟩
    have hlu : u≤w/q := (le_div_iff₀ hq).2 (by simpa [mul_comm] using hc)
    have habs : |u-w|≤w/q+w :=
        (abs_sub _ _).trans
            (by simpa [abs_of_nonneg hu,abs_of_nonneg hw] using add_le_add_right hlu w)
    rw [dev,ite_eq_right hz,abs_div,abs_of_pos hs]
    calc
      _ ≤ (w/q+w)/Real.sqrt w := div_le_div_of_nonneg_right habs hs.le
      _ = Real.sqrt w*(1/q+1) := by
        have hsq := Real.sq_sqrt hw
        field_simp
        nlinarith
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hs1 (show 0≤1/q+1 by positivity)

omit [Fintype τ] [DecidableEq τ] in
theorem divergence_nonneg (u w q : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hq : 0 < q) (hc : q * u ≤ w) : 0≤divg u w := by
  by_cases hz : w=0
  · have hu0 : u=0 := by rw [hz] at hc; nlinarith
    norm_num [divg,dev,hz,hu0]
  · have hs : 0<Real.sqrt w := Real.sqrt_pos.2 (lt_of_le_of_ne hw (Ne.symm hz))
    have he : divg u w = (Real.sqrt u-Real.sqrt w)^2/(2*Real.sqrt w) := by
      unfold divg dev
      rw [ite_eq_right hz]
      field_simp
      nlinarith [Real.sq_sqrt hu,Real.sq_sqrt hw]
    rw [he]
    positivity

omit [Fintype τ] [DecidableEq τ] in
theorem deviation_sq_le_divg (u w q : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (hc : q * u ≤ w) :
    (dev u w)^2 ≤ (8/Real.sqrt q)*divg u w := by
  by_cases hz : w=0
  · have hu0 : u=0 := by rw [hz] at hc; nlinarith
    simp [dev,divg,hz,hu0]
  · have hs : 0<Real.sqrt w := Real.sqrt_pos.2 (lt_of_le_of_ne hw (Ne.symm hz))
    have hs1 : Real.sqrt w≤1 := (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith⟩
    have ht : 0≤Real.sqrt u := Real.sqrt_nonneg _
    have ht1 : Real.sqrt u≤1 := (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith⟩
    have he : divg u w = (Real.sqrt u-Real.sqrt w)^2/(2*Real.sqrt w) := by
      unfold divg dev
      rw [ite_eq_right hz]
      field_simp
      nlinarith [Real.sq_sqrt hu,Real.sq_sqrt hw]
    rw [dev,ite_eq_right hz,he]
    have H := relative_divergence_sq (Real.sqrt w) (Real.sqrt u) q hs hs1 ht ht1 hq hq1
      (by simpa [Real.sq_sqrt hu,Real.sq_sqrt hw] using hc)
    simpa [Real.sq_sqrt hu,Real.sq_sqrt hw] using H

omit [Fintype τ] [DecidableEq τ] in
theorem divg_bound (u w q : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hq : 0 < q) (hc : q * u ≤ w) :
    |divg u w|≤1+(1/q+1)/2+1 := by
  have h := dev_bound u w q hu hw hw1 hq hc
  have hs : Real.sqrt w≤1 := (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith⟩
  have ht : Real.sqrt u≤1 := (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith⟩
  unfold divg
  calc
    _ ≤ |Real.sqrt w+dev u w/2|+|Real.sqrt u| := abs_sub _ _
    _ ≤ (|Real.sqrt w|+|dev u w/2|)+|Real.sqrt u| := by
        linarith [abs_add_le (Real.sqrt w) (dev u w/2)]
    _ ≤ _ := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg u),abs_div,abs_of_pos
          (by norm_num : (0:ℝ)<2)]
      linarith

private theorem bound_integrable (f : X → ℝ) (C : ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hb x))

private theorem bound_mul_integrable (f g : X → ℝ) (C D : ℝ) (hf : Measurable f)
    (hg : Measurable g) (hC : 0 ≤ C) (hfC : ∀ x, |f x| ≤ C) (hgD : ∀ x, |g x| ≤ D) :
    Integrable (fun x=>f x*g x) μ := by
  apply bound_integrable μ _ (C*D) (hf.mul hg)
  intro x
  change |f x*g x| ≤ C*D
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hfC x) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hgD x) hC)

omit [Fintype τ] [DecidableEq τ] in
theorem real_pair_CS (f g : X → ℝ) (C D : ℝ)
    (hf : Measurable f) (hg : Measurable g) (_hC : 0 ≤ C)
    (hfC : ∀ x, |f x| ≤ C) (hgD : ∀ x, |g x| ≤ D) :
    (∫ x,f x*g x ∂μ)^2≤(∫ x,(f x)^2 ∂μ)*(∫ x,(g x)^2 ∂μ) := by
  have hfLp : MemLp f (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hf.aestronglyMeasurable C
        (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hfC x))
  have hgLp : MemLp g (ENNReal.ofReal 2) μ :=
    MemLp.of_bound hg.aestronglyMeasurable D
        (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hgD x))
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ:=μ) Real.HolderConjugate.two_two hfLp hgLp
  have h1 : (∫ x,‖f x‖ ^ (2:ℝ) ∂μ) = ∫ x,(f x)^2 ∂μ := by
    congr with x
    rw [Real.rpow_two,Real.norm_eq_abs,sq_abs]
  have h2 : (∫ x,‖g x‖ ^ (2:ℝ) ∂μ) = ∫ x,(g x)^2 ∂μ := by
    congr with x
    rw [Real.rpow_two,Real.norm_eq_abs,sq_abs]
  rw [h1,h2] at hh
  have hs : (1/2:ℝ)=1/2 := rfl
  simp only [←Real.sqrt_eq_rpow] at hh
  have hfg := norm_integral_le_integral_norm (μ:=μ) (f:=fun x=>f x*g x)
  rw [Real.norm_eq_abs] at hfg
  simp only [norm_mul] at hfg
  have he : |∫ x,f x*g x ∂μ| ≤
      Real.sqrt (∫ x,(f x)^2 ∂μ)*Real.sqrt (∫ x,(g x)^2 ∂μ) := hfg.trans hh
  have hA : 0≤∫ x,(f x)^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  have hB : 0≤∫ x,(g x)^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  have hsq := (sq_le_sq₀ (abs_nonneg _)
      (by positivity : 0≤Real.sqrt (∫ x,(f x)^2 ∂μ)*Real.sqrt (∫ x,(g x)^2 ∂μ))).mpr he
  simpa [sq_abs,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB] using hsq

omit [Fintype τ] [DecidableEq τ] in
theorem actual_relative_child_price (u w h : X → ℝ) (q M t C : ℝ)
    (hu : Measurable u) (hw : Measurable w) (hh : Measurable h)
    (hub : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hwb : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hC : 0 ≤ C) (hhb : ∀ x, |h x| ≤ C) (hM : 0 < M)
    (henergy : (∫ x, (h x) ^ 2 ∂μ) ≤ M)
    (hq : 0 < q) (hq1 : q ≤ 1) (hchild : ∀ x, q * u x ≤ w x)
    (ht : 0 ≤ t) (htest : t ≤ |∫ x, h x * dev (u x) (w x) ∂μ|) :
    Real.sqrt q*t^2/(8*M)≤∫ x,divg (u x) (w x) ∂μ := by
  have hdM := dev_measurable u w hu hw
  have hdB (x : X) : |dev (u x) (w x)|≤1/q+1 :=
    dev_bound _ _ _ (hub x).1 (hwb x).1 (hwb x).2 hq (hchild x)
  have hCS := real_pair_CS μ h (fun x=>dev (u x) (w x)) C (1/q+1) hh hdM hC hhb hdB
  have hdevN : 0≤∫ x,(dev (u x) (w x))^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  have hfirst := hCS.trans (mul_le_mul_of_nonneg_right henergy hdevN)
  have hdivM := divg_measurable u w hu hw
  have hdivB (x : X) : |divg (u x) (w x)|≤1+(1/q+1)/2+1 :=
    divg_bound _ _ _ (hub x).1 (hub x).2 (hwb x).1 (hwb x).2 hq (hchild x)
  have hdevI : Integrable (fun x=>(dev (u x) (w x))^2) μ := by
    apply bound_integrable μ _ ((1/q+1)^2) (hdM.pow_const 2)
    intro x
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdB x) 2
  have hdivI : Integrable (fun x=>divg (u x) (w x)) μ := bound_integrable μ _ _ hdivM hdivB
  have hsecond : (∫ x,(dev (u x) (w x))^2 ∂μ) ≤
      (8/Real.sqrt q)*(∫ x,divg (u x) (w x) ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono hdevI (hdivI.const_mul _) (fun x =>
      deviation_sq_le_divg _ _ _ (hub x).1 (hub x).2 (hwb x).1 (hwb x).2 hq hq1 (hchild x))
  have ht2 : t^2≤(∫ x,h x*dev (u x) (w x) ∂μ)^2 := by
    simpa [sq_abs] using (sq_le_sq₀ ht (abs_nonneg _)).mpr htest
  have hthird := ht2.trans (hfirst.trans (mul_le_mul_of_nonneg_left hsecond hM.le))
  have hsq : 0<Real.sqrt q := Real.sqrt_pos.2 hq
  apply (div_le_iff₀ (by positivity : 0<8*M)).2
  have hfour := mul_le_mul_of_nonneg_left hthird hsq.le
  rw [show Real.sqrt q * (M*((8/Real.sqrt q)*(∫ x,divg (u x) (w x) ∂μ))) =
      (8*M)*(∫ x,divg (u x) (w x) ∂μ) by field_simp] at hfour
  nlinarith

end RelativeMeasureEntropy


end
end FourierBank
