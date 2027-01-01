/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DhD
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import LeanPool.MandelbrotLocalConnectivity.StrH

/-! # The weak `∂Bar`-derivative of a Cauchy transform along a holomorphic map

`pair0`: `∫ ν Φ = - ∫ (Pν) ∂BarΦ` for a bounded `ν` with bounded support (`P` the Cauchy
transform). `chain`: the same for `(Pν) ∘ h`, `h` holomorphic and injective: its weak
`∂Bar`-derivative is `ν(h) conj h'`.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate ENNReal ContDiff

noncomputable section
namespace MLC.Dh
open MLC.BersR MLC.Mr MLC.Str NoWanderingDomains

/-- bounded measurable functions with support in `|z| ≤ R` -/
structure Bm (ν : ℂ → ℂ) (C R : ℝ) : Prop where
  meas : Measurable ν
  bd : ∀ z, ‖ν z‖ ≤ C
  supp : ∀ z, R < ‖z‖ → ν z = 0

variable {ν : ℂ → ℂ} {C R : ℝ}

lemma Bm.memLp (H : Bm ν C R) (p : ℝ≥0∞) : MemLp ν p volume := by
  obtain ⟨V, -, h⟩ := lp_bd (p := p) R
  exact (h ν C H.meas H.bd H.supp).1

lemma Bm.int (H : Bm ν C R) : Integrable ν := memLp_one_iff_integrable.1 (H.memLp 1)

lemma Bm.cont (H : Bm ν C R) : Continuous (cauchyTransform ν) :=
  continuous_cauchyTransform_of_memLp_of_support (p := 4) (by norm_num) (by norm_num)
    (H.memLp 4) H.supp

lemma ker_int (r : ℝ) :
    Integrable fun w : ℂ => (closedBall (0 : ℂ) r).indicator (fun _ => (1 : ℂ)) w / w :=
  by
  have h : Bm ((closedBall (0 : ℂ) r).indicator fun _ => (1 : ℂ)) 1 r :=
    by
    refine
      ⟨measurable_const.indicator measurableSet_closedBall, fun z => ?_, fun z hz =>
        indicator_of_notMem (fun h => hz.not_ge (mem_closedBall_zero_iff.1 h)) _⟩
    refine (norm_indicator_le_norm_self _ _).trans (by simp)
  simpa using
    integrable_div_sub_of_memLp_of_support (p := 4) (by norm_num) (by norm_num) (h.memLp 4)
      h.supp 0

lemma dzbar_cont {Φ : ℂ → ℂ} (h : ContDiff ℝ 1 Φ) : Continuous (dzbar Φ) := by
  have h1 := h.continuous_fderiv one_ne_zero
  unfold dzbar
  fun_prop

lemma dzbar_supp {Φ : ℂ → ℂ} {z : ℂ} (h : z ∉ tsupport Φ) : dzbar Φ z = 0 :=
  by
  have h1 : fderiv ℝ Φ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h2 => h (tsupport_fderiv_subset ℝ h2)
  simp [dzbar, h1]

/-- a function continuous with compact support is bounded with bounded support -/
lemma bm_of {u : ℂ → ℂ} (hu : Continuous u) (h : HasCompactSupport u) : ∃ C R, Bm u C R :=
  by
  obtain ⟨C, hC⟩ := hu.bounded_above_of_compact_support h
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall 0
  exact
    ⟨C, R, hu.measurable, hC, fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h1 =>
        hz.not_ge (mem_closedBall_zero_iff.1 (hR h1))⟩

/-- **the weak `∂Bar`-derivative of the Cauchy transform** -/
theorem pair0 (H : Bm ν C R) {Φ : ℂ → ℂ} (h : ContDiff ℝ 1 Φ) (hc : HasCompactSupport Φ) :
    ∫ z, ν z * Φ z = -∫ z, cauchyTransform ν z * dzbar Φ z :=
  by
  set u := dzbar Φ with hu
  have huc : HasCompactSupport u :=
    hc.mono' fun z hz => by by_contra h1; exact hz (dzbar_supp h1)
  obtain ⟨C', R', H'⟩ := bm_of (dzbar_cont h) huc
  have hP : ∀ z, Φ z = cauchyTransform u z := fun z => (cauchyTransform_dzbar h hc z).symm
  have hJ :
    Integrable (fun p : ℂ × ℂ => ν p.1 * u p.2 / (p.2 - p.1)) (volume.prod volume) :=
    by
    have h1 :=
      (H.int.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) (ker_int (R + R'))).swap
    have h2 :=
      h1.mul_bdd (c := C') (H'.meas.comp measurable_snd).aestronglyMeasurable
        (.of_forall fun p => H'.bd _)
    refine h2.congr (.of_forall fun p => ?_)
    simp only [Function.comp, Prod.swap, ContinuousLinearMap.mul_apply']
    by_cases h3 : p.2 - p.1 ∈ closedBall (0 : ℂ) (R + R')
    · rw [indicator_of_mem h3]; ring
    · rw [indicator_of_notMem h3]
      rcases le_or_gt ‖p.1‖ R with h4 | h4
      · rcases le_or_gt ‖p.2‖ R' with h5 | h5
        · exact
            absurd (mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (by linarith))) h3
        · have h6 : u p.2 = 0 := H'.supp _ h5
          change _ * u p.2 = _; rw [h6]; ring
      · rw [H.supp _ h4]; ring
  have h1 := integral_integral_swap (f := fun z ζ => ν z * u ζ / (ζ - z)) hJ
  have h2 : ∀ z, ν z * Φ z = -(1 / (Real.pi : ℂ)) * ∫ ζ, ν z * u ζ / (ζ - z) := fun z =>
    by
    rw [hP, cauchyTransform, mul_left_comm, ← integral_const_mul]
    simp only [mul_div_assoc]
  have h3 :
    ∀ ζ, cauchyTransform ν ζ * u ζ = (1 / (Real.pi : ℂ)) * ∫ z, ν z * u ζ / (ζ - z) :=
    fun ζ =>
    by
    have e : ∀ z, ν z * u ζ / (ζ - z) = -(ν z / (z - ζ) * u ζ) := fun z => by
      rw [← neg_sub z ζ, div_neg]; ring
    simp only [e]
    rw [integral_neg, integral_mul_const, cauchyTransform]; ring
  simp only [h2, h3]
  rw [integral_const_mul, integral_const_mul, h1]; ring

/-- the change of variables under a holomorphic injection -/
lemma cov {h : ℂ → ℂ} {B : Set ℂ} (hB : IsOpen B) (hd : DifferentiableOn ℂ h B)
    (hi : InjOn h B) (G : ℂ → ℂ) :
    ∫ w in h '' B, G w = ∫ z in B, deriv h z * conj (deriv h z) * G (h z) :=
  by
  have h1 : ∀ z ∈ B, HasDerivAt h (deriv h z) z := fun z hz =>
    (hd.differentiableAt (hB.mem_nhds hz)).hasDerivAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hB.measurableSet (f' := fun z =>
      fderiv ℝ h z)
      (fun z hz => (RingD.fderiv_hol (h1 z hz)).1.hasFDerivAt.hasFDerivWithinAt) hi]
  refine setIntegral_congr_fun hB.measurableSet fun z hz => ?_
  rw [(RingD.fderiv_hol (h1 z hz)).2.2, abs_of_nonneg (sq_nonneg _), mul_conj,
    normSq_eq_norm_sq, real_smul]

lemma alg1 {a b c d : ℂ} (h : a ≠ 0) : c * b * d = a * b * (c * (d / a)) := by field_simp

lemma alg2 {a b P x y : ℂ} (h : a ≠ 0) (e : x * b = y * a⁻¹) : P * y = a * b * (P * x) := by
  have h1 : y = a * (x * b) := by rw [e, mul_comm y, mul_inv_cancel_left₀ h]
  rw [h1]; ring

/-- **the weak `∂Bar`-derivative of `(Pν) ∘ h`** is `ν(h) conj h'` -/
theorem chain (H : Bm ν C R) {h φ : ℂ → ℂ} {B : Set ℂ} (hB : IsOpen B)
    (hd : DifferentiableOn ℂ h B) (hi : InjOn h B) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
    ∫ z, ν (h z) * conj (deriv h z) * φ z = -∫ z, cauchyTransform ν (h z) * dzbar φ z :=
  by
  set ι := Function.invFunOn h B with hι
  have hB' : IsOpen (h '' B) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hB hd.continuousOn hi rfl
  have hιd : DifferentiableOn ℂ ι (h '' B) := DifferentiableOn.invFunOn hd hB hi
  have hιh : ∀ z ∈ B, ι (h z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hh0 : ∀ z ∈ B, deriv h z ≠ 0 := fun z hz => Koebe.deriv_ne_zero_of_injOn hB hd hi hz
  have hhd : ∀ z ∈ B, HasDerivAt h (deriv h z) z := fun z hz =>
    (hd.differentiableAt (hB.mem_nhds hz)).hasDerivAt
  set k : ℂ → ℂ := fun z => φ z / deriv h z with hk
  have hks : ∀ z ∉ tsupport φ, k z = 0 := fun z hz => by
    rw [hk]; dsimp only
    rw [image_eq_zero_of_notMem_tsupport hz, zero_div]
  have hid : ∀ z ∈ B, DifferentiableAt ℂ (fun z => (deriv h z)⁻¹) z := fun z hz =>
    ((hd.deriv hB).differentiableAt (hB.mem_nhds hz)).inv (hh0 z hz)
  set T := h '' tsupport φ with hT
  have hTc : IsCompact T := hc.isCompact.image_of_continuousOn (hd.continuousOn.mono hs)
  have hTB : T ⊆ h '' B := image_mono hs
  set Φ : ℂ → ℂ := (h '' B).indicator fun w => k (ι w) with hΦ
  have hΦh : ∀ z ∈ B, Φ (h z) = k z := fun z hz => by
    rw [hΦ, indicator_of_mem (mem_image_of_mem h hz), hιh z hz]
  have hΦ0 : ∀ w ∉ T, Φ w = 0 := fun w hw =>
    by
    by_cases h1 : w ∈ h '' B
    · obtain ⟨z, hz, rfl⟩ := h1
      rw [hΦh z hz]; exact hks z fun h2 => hw (mem_image_of_mem h h2)
    · exact indicator_of_notMem h1 _
  have hΦs : tsupport Φ ⊆ T :=
    closure_minimal (fun w hw => by by_contra h1; exact hw (hΦ0 w h1)) hTc.isClosed
  have hΦc : HasCompactSupport Φ := hTc.of_isClosed_subset (isClosed_tsupport _) hΦs
  have hΦd : ContDiff ℝ 1 Φ :=
    contDiff_iff_contDiffAt.2 fun w =>
      by
      by_cases h1 : w ∈ h '' B
      · have h2 : Φ =ᶠ[𝓝 w] fun w => k (ι w) := by
          filter_upwards [hB'.mem_nhds h1] with x hx using indicator_of_mem hx _
        refine ContDiffAt.congr_of_eventuallyEq ?_ h2
        have h3 : ContDiffAt ℝ 1 ι w :=
          (hιd.contDiffOn hB' |>.contDiffAt (hB'.mem_nhds h1)).restrict_scalars ℝ
        have h4 : ι w ∈ B := Function.invFunOn_mem h1
        have h5 : ContDiffAt ℝ 1 (fun z => (deriv h z)⁻¹) (ι w) :=
          (DifferentiableOn.contDiffOn (fun z hz => (hid z hz).differentiableWithinAt)
                  hB |>.contDiffAt
                (hB.mem_nhds h4)).restrict_scalars
            ℝ
        have h6 : ContDiffAt ℝ 1 k (ι w) := by
          simp only [hk, div_eq_mul_inv]
          exact hφ.contDiffAt.mul h5
        exact h6.comp w h3
      · have h2 : Φ =ᶠ[𝓝 w] fun _ => 0 := by
          filter_upwards [hTc.isClosed.isOpen_compl.mem_nhds fun h => h1 (hTB h)] with x hx
            using hΦ0 x hx
        exact contDiffAt_const.congr_of_eventuallyEq h2
  have hdz : ∀ z ∈ B, dzbar Φ (h z) * conj (deriv h z) = dzbar φ z * (deriv h z)⁻¹ :=
    fun z hz =>
    by
    rw [← (comp_right (hΦd.differentiable one_ne_zero (h z)) (hhd z hz)).2]
    have h1 : (fun u => Φ (h u)) =ᶠ[𝓝 z] fun u => φ u * (deriv h u)⁻¹ :=
      by
      filter_upwards [hB.mem_nhds hz] with x hx
      rw [hΦh x hx, hk]; exact div_eq_mul_inv _ _
    rw [dzbar, h1.fderiv_eq (𝕜 := ℝ), ← dzbar]
    have h2 :=
      dzbar_mul (f := φ) (g := fun z => (deriv h z)⁻¹) (hφ.differentiable one_ne_zero z)
        ((hid z hz).restrictScalars ℝ)
    rw [dz_hol (hid z hz), mul_zero] at h2
    rw [zero_add] at h2; rw [h2, mul_comm]
  have h1 := pair0 H hΦd hΦc
  have e1 : ∫ w, ν w * Φ w = ∫ w in h '' B, ν w * Φ w :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
        rw [hΦ0 w fun h => hw (hTB h), mul_zero]).symm
  have e2 :
    ∫ w, cauchyTransform ν w * dzbar Φ w = ∫ w in h '' B, cauchyTransform ν w * dzbar Φ w :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
        rw [dzbar_supp fun h => hw (hTB (hΦs h)), mul_zero]).symm
  have e3 :
    ∫ z, ν (h z) * conj (deriv h z) * φ z = ∫ z in B, ν (h z) * conj (deriv h z) * φ z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hw (hs h), mul_zero]).symm
  have e4 :
    ∫ z, cauchyTransform ν (h z) * dzbar φ z =
      ∫ z in B, cauchyTransform ν (h z) * dzbar φ z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
        rw [dzbar_supp fun h => hw (hs h), mul_zero]).symm
  rw [e1, e2, cov hB hd hi, cov hB hd hi] at h1
  rw [e3, e4]
  have f1 :
    ∀ z ∈ B,
      ν (h z) * conj (deriv h z) * φ z =
        deriv h z * conj (deriv h z) * (ν (h z) * Φ (h z)) :=
    fun z hz => by rw [hΦh z hz]; exact alg1 (hh0 z hz)
  have f2 :
    ∀ z ∈ B,
      cauchyTransform ν (h z) * dzbar φ z =
        deriv h z * conj (deriv h z) * (cauchyTransform ν (h z) * dzbar Φ (h z)) :=
    fun z hz => alg2 (hh0 z hz) (hdz z hz)
  rw [setIntegral_congr_fun hB.measurableSet f1, setIntegral_congr_fun hB.measurableSet f2,
    h1]

end MLC.Dh
