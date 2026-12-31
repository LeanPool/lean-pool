/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import LeanPool.MandelbrotLocalConnectivity.Sides
public import LeanPool.MandelbrotLocalConnectivity.Reflection
public import LeanPool.MandelbrotLocalConnectivity.Cylinder
public import LeanPool.MandelbrotLocalConnectivity.Mandelbrot

/-! # Section 6 of the primitive-copies paper [Jas26a]: recovering a restriction for the polynomial

* `lemma_6_2_a`, `lemma_6_2_b`: heights of circles in cylinders, with explicit `s` and `δ` (`δ`
  depends on `s` only).
* `lemma_6_5`: the circle estimate, with no hypothesis beyond those of the paper.
* `lemma_6_4`: the pullback of a disk by the return.
* `proposition_6_1`: the restriction of `f_c^p`.

Accepted inputs: `QCFacts` (quasiconformal maps) and the covering data `Funnels`, `Pull`. New
input: `Lemma63`. -/

@[expose] public section

open Set Filter Topology Complex Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.Funnel

/-! ## 6.1 Heights in cylinders -/

/-- The strip `0 < Im z < h`: the universal cover of the cylinder `A_h = (ℝ/ℤ) × (0,h)`. -/
def S (h : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < h}

lemma isOpen_S (h : ℝ) : IsOpen (S h) := isOpen_Ioo.preimage continuous_im

lemma S_mono {h h' : ℝ} (H : h ≤ h') : S h ⊆ S h' := fun _ hz => ⟨hz.1, hz.2.trans_le H⟩

/--
`J` is (a lift of) a holomorphic map `A_m → A_h'` of degree one on fundamental groups that takes the
lower end to the lower end. -/
structure Hol (J : ℂ → ℂ) (m h' : ℝ) : Prop where
  diff : DifferentiableOn ℂ J (S m)
  period : ∀ z ∈ S m, J (z + 1) = J z + 1
  maps : ∀ z ∈ S m, J z ∈ S h'
  lower : ∀ η > 0, ∃ d > 0, ∀ z ∈ S m, z.im < d → (J z).im ≤ η

namespace Hol
variable {J : ℂ → ℂ} {m h' : ℝ} (H : Hol J m h')
include H

/-- In the coordinate `s = z / i` of `MLC.Harnack`. -/
lemma half {x₀ : ℝ} (hx : 0 < x₀) (hm : 2 * x₀ ≤ m) :
    Harnack.Half (fun s => -(2 * π * I) * J (I * s)) x₀ 1 := by
  have hpi := Real.pi_pos
  have hmem : ∀ s : ℂ, 0 < s.re → s.re < 2 * x₀ → I * s ∈ S m := fun s h1 h2 => by
    simp only [S, mem_ofPred_eq, I_mul_im]
    exact ⟨h1, by linarith⟩
  have hre : ∀ w : ℂ, (-(2 * π * I) * w).re = 2 * π * w.im := fun w => by simp
  refine ⟨hx, one_pos, ?_, fun s h1 h2 => ?_, fun η hη => ?_, fun s h1 h2 => ?_⟩
  · have : DifferentiableOn ℂ (fun s => J (I * s)) {s | 0 < s.re ∧ s.re < 2 * x₀} :=
      H.diff.comp (differentiable_id.const_mul I).differentiableOn fun s hs => hmem s hs.1 hs.2
    exact this.const_mul _
  · rw [hre]; exact mul_pos (by positivity) (H.maps _ (hmem s h1 h2)).1
  · obtain ⟨d, hd, h⟩ := H.lower (η / (2 * π)) (by positivity)
    refine ⟨d, hd, fun s h1 h2 h3 => ?_⟩
    have := h _ (hmem s h1 h3) (by simpa using h2)
    rw [hre]; rwa [le_div_iff₀' (by positivity)] at this
  · have h3 := H.period (I * (s + (1 : ℝ) * I)) (hmem _ (by simpa using h1) (by simpa using h2))
    have e : I * (s + (1 : ℝ) * I) + 1 = I * s := by
      push_cast; linear_combination I_mul_I
    rw [e] at h3
    linear_combination (2 * π * I) * h3

/-- Harnack's inequality with the mean value `t` on the circle of height `t`: the two-sided estimate
`e^{-2/x₀} t ≤ Im J ≤ e^{2/x₀} t` below height `x₀ ≤ m/2`. -/
lemma two_sided {x₀ : ℝ} (hx : 0 < x₀) (hm : 2 * x₀ ≤ m) {z : ℂ} (h0 : 0 < z.im) (h1 : z.im ≤ x₀) :
    Real.exp (-(2 / x₀)) * z.im ≤ (J z).im ∧ (J z).im ≤ Real.exp (2 / x₀) * z.im := by
  have hpi := Real.pi_pos
  obtain ⟨G, hG, hGe⟩ := (H.half hx hm).exists_lift
  have hs : (-I * z).re = z.im := by simp
  have hGz : (G (-I * z)).re = 2 * π * (J z).im := by
    rw [hGe _ (by rwa [hs])]
    have : I * (-I * z) = z := by linear_combination (-z) * I_mul_I
    simp only [this]; simp
  constructor
  · have := hG.compare (σ := -1) (m := -(2 * π * Real.exp (-(2 / x₀))))
      (fun y => by have := (hG.bounds_line y).1; simp only [div_one, mul_one] at this; linarith)
      (s := -I * z) (by rw [hs]; exact h0.le) (by rwa [hs])
    rw [hGz, hs] at this
    have h2 : 2 * π * (Real.exp (-(2 / x₀)) * z.im) ≤ 2 * π * (J z).im := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  · have := hG.compare (σ := 1) (m := 2 * π * Real.exp (2 / x₀))
      (fun y => by have := (hG.bounds_line y).2; simp only [div_one, mul_one] at this; linarith)
      (s := -I * z) (by rw [hs]; exact h0.le) (by rwa [hs])
    rw [hGz, hs] at this
    have h2 : 2 * π * (J z).im ≤ 2 * π * (Real.exp (2 / x₀) * z.im) := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)

/-- Comparison with the linear function with boundary values `0` and `h'`. -/
lemma le_linear {z : ℂ} (hz : z ∈ S m) : (J z).im ≤ h' / m * z.im :=
  by
  have hpi := Real.pi_pos
  have hm : 0 < m := hz.1.trans hz.2
  have hh : 0 < h' := (H.maps z hz).1.trans (H.maps z hz).2
  have hx : 0 < m / 2 := by positivity
  obtain ⟨G, hG, hGe⟩ := (H.half hx (by linarith)).exists_lift
  have hGs : ∀ s : ℂ, 0 < s.re → s.re < m → 0 < (G s).re ∧ (G s).re < 2 * π * h' :=
    by
    intro s h1 h2
    have h3 := H.maps (I * s) (by
      simpa only [S, mem_ofPred_eq, I_mul_im] using And.intro h1 h2)
    rw [hGe s h1]
    simp only [neg_mul, neg_re, mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      I_re, I_im]
    constructor <;>
      nlinarith [h3.1, h3.2]
        -- the estimate on a slightly lower cylinder
  have key : ∀ m', z.im < m' → m' < m → (J z).im * m' ≤ h' * z.im :=
    by
    intro m' h1 h2
    have hm' : 0 < m' := hz.1.trans h1
    set c := 2 * π * h' / m'
    have hc : 0 < c := by positivity
    let F : ℂ → ℂ := fun s => exp (G s - c * s)
    have hFn : ∀ s, ‖F s‖ = Real.exp ((G s).re - c * s.re) := fun s => by
      simp [F, Complex.norm_exp]
    have hFd : DiffContOnCl ℂ F (re ⁻¹' Ioo 0 m') :=
      by
      refine DifferentiableOn.diffContOnCl ?_
      rw [Complex.closure_preimage_re, closure_Ioo hm'.ne]
      intro w hw
      have := hG.diffAt (s := w) (by linarith [hw.1]) (by linarith [hw.2])
      exact ((this.sub (differentiableAt_id.const_mul _)).cexp).differentiableWithinAt
    have hs : (-I * z).re = z.im := by simp
    have h3 : ‖F (-I * z)‖ ≤ 1 :=
      by
      refine
        PhragmenLindelof.vertical_strip hFd ?_ (fun w hw => ?_) (fun w hw => ?_)
          (by rw [hs]; exact hz.1.le) (by rw [hs]; exact h1.le)
      · refine ⟨0, by rw [sub_zero]; exact div_pos hpi hm', 0, ?_⟩
        refine Asymptotics.IsBigO.of_bound (Real.exp (2 * π * h')) ?_
        refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
        rw [hFn]
        simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
        refine Real.exp_le_exp.2 ?_
        have := (hGs w hw.1 (hw.2.trans h2)).2
        have h4 : 0 < c * w.re := mul_pos hc hw.1
        linarith
      · rw [hFn, hG.re_zero w hw, hw]; simp
      · rw [hFn, Real.exp_le_one_iff, hw]
        have := (hGs w (by rw [hw]; exact hm') (by rw [hw]; exact h2)).2
        have e : c * m' = 2 * π * h' := div_mul_cancel₀ _ hm'.ne'
        linarith
    rw [hFn, Real.exp_le_one_iff, hs, hGe _ (by rw [hs]; exact hz.1)] at h3
    have e : I * (-I * z) = z := by linear_combination (-z) * I_mul_I
    simp only [e] at h3
    have e2 : (-(2 * π * I) * J z).re = 2 * π * (J z).im := by simp
    rw [e2] at h3
    have h4 : 2 * π * (J z).im ≤ 2 * π * h' * z.im / m' :=
      by
      have : c * z.im = 2 * π * h' * z.im / m' := by simp only [c]; ring
      linarith
    rw [le_div_iff₀ hm'] at h4
    have h5 : 2 * π * ((J z).im * m') ≤ 2 * π * (h' * z.im) := by linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have h6 : (J z).im * m ≤ h' * z.im :=
    by
    have ht : Tendsto (fun x => (J z).im * x) (𝓝[<] m) (𝓝 ((J z).im * m)) :=
      ((continuous_const.mul continuous_id).tendsto m).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hz.2] with x hx using key x hx.1 hx.2
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]; exact h6

/--
The deficit: if `h' > m`, Harnack's inequality for the nonnegative harmonic function `(h'/m) t -
Im J`,
whose mean at height `t` is `(h'/m - 1) t`. -/
lemma deficit (hmh : m < h') {x₀ : ℝ} (hx : 0 < x₀) (hm : 2 * x₀ ≤ m) {z : ℂ}
    (h0 : 0 < z.im) (h1 : z.im ≤ x₀) :
    (J z).im ≤ z.im * (h' / m - (h' / m - 1) * Real.exp (-(2 / x₀))) :=
  by
  have hpi := Real.pi_pos
  have hm0 : 0 < m := by linarith
  set c := h' / m
  have hc : 1 < c := (one_lt_div hm0).2 hmh
  set q := Real.exp (-(2 / x₀))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 :=
    Real.exp_le_one_iff.2
      (by
        have : 0 < 2 / x₀ := by positivity
        linarith)
        -- for a slightly larger slope the difference is strictly positive
  have key : ∀ a > c, (J z).im ≤ z.im * (a - (a - 1) * q) :=
    by
    intro a ha
    have ha1 : 0 < a - 1 := by linarith
    have ha0 : 0 < a := by linarith
    let u : ℂ → ℂ := fun s =>
      ((2 * π * a : ℝ) * s - -(2 * π * I) * J (I * s)) / ((a - 1 : ℝ) : ℂ)
    have hH := H.half hx hm
    have hure : ∀ s, (u s).re = 2 * π * (a * s.re - (J (I * s)).im) / (a - 1) := fun s => by
      simp only [u]; rw [Complex.div_ofReal_re]; congr 1; simp; ring
    have hle :
      ∀ s : ℂ,
        0 < s.re → s.re < 2 * x₀ → 0 < (u s).re ∧ (u s).re ≤ 2 * π * a / (a - 1) * s.re :=
      by
      intro s h2 h3
      have hsm : I * s ∈ S m := by
        simp only [S, mem_ofPred_eq, I_mul_im]
        exact ⟨h2, by linarith⟩
      have h4 := H.le_linear hsm
      have h5 := (H.maps _ hsm).1
      simp only [mul_im, I_re, zero_mul, I_im, one_mul, zero_add] at h4
      have h6 : c * s.re < a * s.re := mul_lt_mul_of_pos_right ha h2
      rw [hure]
      refine ⟨div_pos (mul_pos (by positivity) ?_) ha1, ?_⟩
      · change _ ≤ c * s.re at h4; linarith
      · rw [div_mul_eq_mul_div, mul_assoc (2 * π)]; gcongr; linarith
    have hU : Harnack.Half u x₀ 1 :=
      by
      refine
        ⟨hx, one_pos, ?_, fun s h2 h3 => (hle s h2 h3).1, fun η hη => ?_, fun s h2 h3 => ?_⟩
      · exact ((differentiable_id.const_mul _).differentiableOn.sub hH.diff).div_const _
      · have hk : 0 < 2 * π * a / (a - 1) := div_pos (by positivity) ha1
        refine
          ⟨η / (2 * π * a / (a - 1)), by positivity, fun s h2 h3 h4 =>
            (hle s h2 h4).2.trans ?_⟩
        rw [lt_div_iff₀' hk] at h3; exact h3.le
      · have h4 := hH.period s h2 h3
        have h5 : ((a - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha1.ne'
        simp only [u]
        rw [h4]; field_simp; push_cast; ring
    obtain ⟨G, hG, hGe⟩ := hU.exists_lift
    have hs : (-I * z).re = z.im := by simp
    have h2 :=
      hG.compare (σ := -1) (m := -(2 * π * q))
        (fun y => by
          have := (hG.bounds_line y).1
          simp only [div_one, mul_one] at this
          linarith)
        (s := -I * z) (by rw [hs]; exact h0.le) (by rwa [hs])
    have e : I * (-I * z) = z := by linear_combination (-z) * I_mul_I
    rw [hGe _ (by rw [hs]; exact h0), hure, e, hs] at h2
    have h3 : 2 * π * q * z.im ≤ 2 * π * (a * z.im - (J z).im) / (a - 1) := by linarith
    rw [le_div_iff₀ ha1] at h3
    have h4 : 2 * π * (q * z.im * (a - 1)) ≤ 2 * π * (a * z.im - (J z).im) := by linarith
    have h5 := le_of_mul_le_mul_left h4 (by positivity)
    linarith
  have ht :
    Tendsto (fun a => z.im * (a - (a - 1) * q)) (𝓝[>] c) (𝓝 (z.im * (c - (c - 1) * q))) :=
    (Continuous.tendsto (by fun_prop) c).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with a ha using key a ha)

end Hol

/-! ### The quasiconformal factor -/

lemma per_int {f : ℂ → ℂ} {h : ℝ} {c : ℂ} (hf : ∀ z ∈ S h, f (z + 1) = f z + c) {z : ℂ}
    (hz : z ∈ S h) (n : ℤ) : f (z + n) = f z + n * c :=
  by
  have hmem : ∀ n : ℤ, z + n ∈ S h := fun n => by simpa [S] using hz
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := hf _ (hmem n)
    push_cast at this ih ⊢
    rw [← add_assoc, this, ih]; ring
  | pred n ih =>
    have := hf _ (hmem (-n - 1))
    push_cast at this ih ⊢
    rw [show z + (-n - 1) + 1 = z + -n by ring, ih] at this
    linear_combination -this

lemma add_int_mem {h : ℝ} {z : ℂ} (hz : z ∈ S h) (n : ℤ) : z + n ∈ S h := by simpa [S] using hz

/-- `χ` is a lift to strips of a homeomorphism `A_h₁ → A_h₂` that preserves the two ends. -/
structure CylHomeo (h₁ h₂ : ℝ) (χ : ℂ → ℂ) : Prop where
  cont : ContinuousOn χ (S h₁)
  maps : MapsTo χ (S h₁) (S h₂)
  period : ∀ z ∈ S h₁, χ (z + 1) = χ z + 1
  inv : ∃ χ' : ℂ → ℂ, ContinuousOn χ' (S h₂) ∧ MapsTo χ' (S h₂) (S h₁) ∧ LeftInvOn χ' χ (S h₁) ∧
    RightInvOn χ' χ (S h₂)
  lower : ∀ η > 0, ∃ d > 0, ∀ z ∈ S h₁, z.im < d → (χ z).im ≤ η
  lower' : ∀ t > 0, ∃ d > 0, ∀ w ∈ S h₂, w.im < d → ∃ z ∈ S h₁, z.im < t ∧ χ z = w

lemma CylHomeo.isOpen_image {h₁ h₂ : ℝ} {χ : ℂ → ℂ} (H : CylHomeo h₁ h₂ χ) {O : Set ℂ}
    (hO : IsOpen O) (hOS : O ⊆ S h₁) : IsOpen (χ '' O) :=
  by
  obtain ⟨χ', hc, hm, hl, hr⟩ := H.inv
  have : χ '' O = S h₂ ∩ χ' ⁻¹' O := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨H.maps (hOS hz), by rw [mem_preimage, hl (hOS hz)]; exact hz⟩
    · rintro ⟨h1, h2⟩; exact ⟨χ' w, h2, hr h1⟩
  rw [this]; exact hc.isOpen_inter_preimage (isOpen_S _) hO

lemma CylHomeo.injOn {h₁ h₂ : ℝ} {χ : ℂ → ℂ} (H : CylHomeo h₁ h₂ χ) : InjOn χ (S h₁) := by
  obtain ⟨χ', -, -, hl, -⟩ := H.inv
  exact hl.injOn

/-- The region below a circle goes below any height that bounds the image of the circle. -/
lemma CylHomeo.below {h₁ h₂ : ℝ} {χ : ℂ → ℂ} (H : CylHomeo h₁ h₂ χ) {t T : ℝ} (ht : t < h₁)
    (hT : ∀ z : ℂ, z.im = t → (χ z).im ≤ T) {z : ℂ} (h0 : 0 < z.im) (h1 : z.im ≤ t)
        : (χ z).im ≤ T := by
  by_contra! hlt
  have hz : z ∈ S h₁ := ⟨h0, h1.trans_lt ht⟩
  have hv := (H.maps hz).1
  obtain ⟨d, hd, hlow⟩ := H.lower ((χ z).im / 2) (by positivity)
  set d' := min (d / 2) z.im
  have hd' : 0 < d' := lt_min (by positivity) h0
  have hdt : d' ≤ t := (min_le_right _ _).trans h1
  -- reduction to a compact rectangle
  have hred : ∀ w ∈ S h₁, w + (-⌊w.re⌋ : ℤ) ∈ S h₁ ∧ (χ (w + (-⌊w.re⌋ : ℤ))).im = (χ w).im ∧
      (w + (-⌊w.re⌋ : ℤ)).re ∈ Icc (0 : ℝ) 1 ∧ (w + (-⌊w.re⌋ : ℤ)).im = w.im := by
    intro w hw
    refine ⟨add_int_mem hw _, ?_, ?_, by simp⟩
    · rw [per_int H.period hw]; simp
    · have := Int.floor_le w.re
      have := Int.lt_floor_add_one w.re
      constructor <;> simp <;> linarith
  have hKs : Icc (0 : ℝ) 1 ×ℂ Icc d' t ⊆ S h₁ := fun w hw => ⟨hd'.trans_le hw.2.1,
      hw.2.2.trans_lt ht⟩
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc d' t) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨-, hz2, hz3, hz4⟩ := hred z hz
  have hzK : z + (-⌊z.re⌋ : ℤ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc d' t := ⟨hz3, by
    rw [mem_preimage, hz4]; exact ⟨min_le_right _ _, h1⟩⟩
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn ⟨_, hzK⟩ (continuous_im.comp_continuousOn (H.cont.mono
      hKs))
  have hzw : (χ z).im ≤ (χ w).im := by rw [← hz2]; exact hmax hzK
  have hall : ∀ u ∈ S h₁, u.im ≤ t → (χ u).im ≤ (χ w).im := by
    intro u hu hut
    rcases le_or_gt d' u.im with h2 | h2
    · obtain ⟨-, hu2, hu3, hu4⟩ := hred u hu
      have : (χ (u + (-⌊u.re⌋ : ℤ))).im ≤ (χ w).im := hmax (show _ ∈ Icc (0 : ℝ) 1 ×ℂ Icc d' t
          from ⟨hu3, by
        rw [mem_preimage, hu4]; exact ⟨h2, hut⟩⟩)
      rwa [hu2] at this
    · have := hlow u hu (h2.trans_le ((min_le_left _ _).trans (by linarith)))
      linarith
  have hwt : w.im < t := lt_of_le_of_ne hw.2.2 fun h => by linarith [hT w h]
  have hop := H.isOpen_image (O := S t) (isOpen_S t) (S_mono ht.le)
  have hmem : χ w ∈ χ '' S t := ⟨w, ⟨hd'.trans_le hw.2.1, hwt⟩, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hop _ hmem
  obtain ⟨u, hu, hue⟩ := hball (show χ w + (r / 2 : ℝ) * I ∈ ball (χ w) r by
    simp [abs_of_pos hr, hr])
  have := hall u (S_mono ht.le hu) hu.2.le
  rw [hue] at this
  simp at this; linarith

/-- The facts on quasiconformal maps that Section 6 uses. `Q κ h₁ h₂ χ` is read as "`χ` is a lift
of a
`κ`-quasiconformal homeomorphism `A_h₁ → A_h₂` that preserves the two ends". Mathlib has no
quasiconformal
maps, so `Q` is a parameter. ALL FIELDS ARE PROVED where used (`Funnel.qcFacts_rot`; pre-2026
textbook facts):
* `homeo`: definition;
* `modulus`: a `κ`-quasiconformal map changes the modulus by at most the factor `κ`;
* `sub`: the same for the cylinder below height `t`; its image is a ring domain, uniformized by `e`;
* `compact`: compactness of normalized quasiconformal maps [Lyu99, Theorem 10.2], Weyl's lemma and
  reflection in
  the boundary lines: as `κ → 1` the height of a fixed circle changes by `o(1)`, uniformly in the
  cylinders. -/
structure QCFacts (Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop) : Prop where
  homeo : ∀ κ h₁ h₂ χ, Q κ h₁ h₂ χ → CylHomeo h₁ h₂ χ
  modulus : ∀ κ h₁ h₂ χ, 1 ≤ κ → 0 < h₁ → Q κ h₁ h₂ χ → h₁ / κ ≤ h₂ ∧ h₂ ≤ κ * h₁
  sub : ∀ κ h₁ h₂ χ t, 1 ≤ κ → Q κ h₁ h₂ χ → 0 < t → t < h₁ → ∃ m' e, t / κ ≤ m' ∧
    DifferentiableOn ℂ e (S m') ∧ InjOn e (S m') ∧ (∀ z ∈ S m', e (z + 1) = e z + 1) ∧
    e '' S m' = χ '' S t ∧ (∀ η > 0, ∃ d > 0, ∀ z ∈ S m', z.im < d → (e z).im ≤ η)
  compact : ∀ t > 0, ∀ ε > 0, ∃ κ₀ > 1, ∀ κ h₁ h₂ χ, 1 ≤ κ → κ ≤ κ₀ → t < h₁ → Q κ h₁ h₂ χ →
    ∀ z : ℂ, z.im = t → |(χ z).im - t| ≤ ε

/-- The conformal case: rotations of a cylinder. It shows that `QCFacts` is satisfiable. -/
def Rot (_ h₁ h₂ : ℝ) (χ : ℂ → ℂ) : Prop := h₁ = h₂ ∧ ∃ a : ℝ, χ = fun z : ℂ => z + (a : ℂ)

lemma qcFacts_rot : QCFacts Rot
    where
  homeo := by
    rintro κ h _ _ ⟨rfl, a, rfl⟩
    refine
      ⟨by fun_prop, fun z hz => by simpa [S] using hz, fun z _ => by ring,
        ⟨fun z : ℂ => z - (a : ℂ), by fun_prop, fun z hz => by simpa [S] using hz,
          fun z _ => by simp, fun z _ => by simp⟩,
        fun η hη => ⟨η, hη, fun z _ h => by simpa using h.le⟩, fun t ht =>
        ⟨t, ht, fun w hw h => ⟨w - a, by simpa [S] using hw, by simpa using h, by simp⟩⟩⟩
  modulus := by
    rintro κ h _ _ hκ hh ⟨rfl, -⟩
    exact ⟨div_le_self hh.le hκ, le_mul_of_one_le_left hh.le hκ⟩
  sub := by
    rintro κ h _ _ t hκ ⟨rfl, a, rfl⟩ ht hth
    refine
      ⟨t, fun z : ℂ => z + (a : ℂ), div_le_self ht.le hκ, by fun_prop, fun z _ w _ h => by
        simpa using h, fun z _ => by ring, rfl, fun η hη =>
        ⟨η, hη, fun z _ h => by simpa using h.le⟩⟩
  compact := by
    intro t _ ε hε
    refine ⟨2, by norm_num, ?_⟩
    rintro κ h _ _ - - - ⟨rfl, a, rfl⟩ z rfl
    simpa using hε.le

/--
**Lemma 6.2(a)**, explicit threshold `s₀ = (ν/8) e^{-16/(3ν)}` for `s`. The paper says "the circle
`{t = s}` is
eventually mapped into `{t < ν/3}` along every sequence with `κ → 1`"; this is the equivalent
statement with
`κ₀`, chosen before the map, and it is stated for the whole region below the circle. -/
theorem lemma_6_2_a {Q} (hQ : QCFacts Q) {ν : ℝ} (hν : 0 < ν) {s : ℝ} (hs : 0 < s)
    (hs0 : s ≤ ν / 8 * Real.exp (-(16 / (3 * ν)))) :
    ∃ κ₀ > 1,
      ∀ κ h h' m χ J,
        1 ≤ κ →
          κ ≤ κ₀ →
            ν ≤ h →
              Q κ h m χ →
                Hol J m h' → ∀ z : ℂ, 0 < z.im → z.im ≤ s → (J (χ z)).im < ν / 3 :=
  by
  obtain ⟨κ₁, hκ₁, hc⟩ := hQ.compact s hs s hs
  refine
    ⟨min κ₁ (4 / 3), lt_min hκ₁ (by norm_num), fun κ h h' m χ J h1 h2 hh hq hJ z hz0 hz1 =>
      ?_⟩
  have hh0 : 0 < h := hν.trans_le hh
  have he : Real.exp (-(16 / (3 * ν))) ≤ 1 :=
    Real.exp_le_one_iff.2
      (by
        have : 0 < 16 / (3 * ν) := by positivity
        linarith)
  have hs1 : s ≤ ν / 8 := hs0.trans (mul_le_of_le_one_right (by positivity) he)
  have hsh : s < h := by linarith
  have hH := hQ.homeo _ _ _ _ hq
  have hm : 3 * ν / 4 ≤ m :=
    by
    refine le_trans ?_ (hQ.modulus _ _ _ _ h1 hh0 hq).1
    rw [le_div_iff₀ (by linarith)]
    nlinarith [h2.trans (min_le_right _ _)]
  have hχ : (χ z).im ≤ 2 * s :=
    hH.below hsh
      (fun w hw => by
        have := (abs_le.1 (hc κ h m χ h1 (h2.trans (min_le_left _ _)) hsh hq w hw)).2;
        linarith)
      hz0 hz1
  have hχS := hH.maps (show z ∈ S h from ⟨hz0, hz1.trans_lt hsh⟩)
  have h3 :=
    (hJ.two_sided (x₀ := 3 * ν / 8) (by positivity) (by linarith) hχS.1 (by linarith)).2
  have e1 : 2 / (3 * ν / 8) = 16 / (3 * ν) := by field_simp; norm_num
  rw [e1] at h3
  have h4 : Real.exp (16 / (3 * ν)) * Real.exp (-(16 / (3 * ν))) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    _ ≤ _ := h3
    _ ≤ Real.exp (16 / (3 * ν)) * (2 * (ν / 8 * Real.exp (-(16 / (3 * ν))))) := by
      gcongr
      linarith
    _ = ν / 4 := by linear_combination (ν / 4) * h4
    _ < _ := by linarith

/-- The gain in Lemma 6.2(b). It depends on `s` only. -/
noncomputable def gain (s : ℝ) : ℝ := s * Real.exp (-(4 / s)) / 4

lemma gain_pos {s : ℝ} (hs : 0 < s) : 0 < gain s := by unfold gain; positivity

lemma gain_lt {s : ℝ} (hs : 0 < s) : gain s < s := by
  have : Real.exp (-(4 / s)) ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 < 4 / s := by positivity
                                                              linarith)
  unfold gain; nlinarith

/-- **Lemma 6.2(b)** with the explicit `δ = s e^{-4/s} / 4`, the same for all `h ≥ ν`. As in (a),
`κ₀` is chosen before
the map (it depends on `ν` and `s`), and the statement covers the region below the circle `{t =
s/2}`. -/
theorem lemma_6_2_b {Q} (hQ : QCFacts Q) {ν s : ℝ} (hs : 0 < s) (hsν : s < ν / 4) :
    ∃ κ₀ > 1, ∀ κ h m χ J, 1 ≤ κ → κ ≤ κ₀ → ν ≤ h → Q κ (h / 2) m χ → Hol J m h →
      ∀ z : ℂ, 0 < z.im → z.im ≤ s / 2 → (J (χ z)).im ≤ s - gain s := by
  set q := Real.exp (-(4 / s)) with hq_def
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 < 4 / s := by positivity
                                                linarith)
  have hν : 0 < ν := by linarith
  set ε := s * q / 24
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ s / 24 := by simp only [ε]; gcongr; exact mul_le_of_le_one_right hs.le hq1
  obtain ⟨κ₁, hκ₁, hc⟩ := hQ.compact (s / 2) (by positivity) ε hε
  refine ⟨min κ₁ (1 + q / 16), lt_min hκ₁ (by linarith), fun κ h m χ J h1 h2 hh hq hJ z hz0 hz1 =>
      ?_⟩
  have hκ : κ ≤ 1 + q / 16 := h2.trans (min_le_right _ _)
  have hh0 : 0 < h := hν.trans_le hh
  have hsh : s / 2 < h / 2 := by linarith
  have hH := hQ.homeo _ _ _ _ hq
  obtain ⟨hm1, hm2⟩ := hQ.modulus _ _ _ _ h1 (by positivity) hq
  rw [div_le_iff₀ (by linarith)] at hm1
  have hm0 : 0 < m := by nlinarith
  set T := s / 2 + ε
  have hχ : (χ z).im ≤ T := hH.below hsh (fun w hw => by
    have := (abs_le.1 (hc κ _ m χ h1 (h2.trans (min_le_left _ _)) hsh hq w hw)).2
    simp only [T]; linarith) hz0 hz1
  have hχS := hH.maps (show z ∈ S (h / 2) from ⟨hz0, hz1.trans_lt hsh⟩)
  have hTm : 2 * T ≤ m := by simp only [T]; nlinarith
  have hmh : m < h := by nlinarith
  have hT0 : 0 < T := by positivity
  have h3 := hJ.deficit hmh hT0 hTm hχS.1 hχ
  set c := h / m
  have hc1 : 1 < c := (one_lt_div hm0).2 hmh
  have hc2 : c ≤ 2 * κ := by rw [div_le_iff₀ hm0]; linarith
  set r := Real.exp (-(2 / T))
  have hr : q ≤ r := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_div_iff₀ hT0 hs]; simp only [T]; linarith
  have h4 : c - (c - 1) * r ≤ 2 * κ - q := by
    have h5 : (c - 1) * q ≤ (c - 1) * r := by gcongr
    have h6 : c * (1 - q) ≤ 2 * κ * (1 - q) := mul_le_mul_of_nonneg_right hc2 (by linarith)
    nlinarith
  have h7 : 0 < 2 * κ - q := by linarith
  calc _ ≤ _ := h3
    _ ≤ (χ z).im * (2 * κ - q) := mul_le_mul_of_nonneg_left h4 hχS.1.le
    _ ≤ T * (2 * κ - q) := mul_le_mul_of_nonneg_right hχ h7.le
    _ ≤ s - gain s := by
      have h8 : 2 * κ - q ≤ 2 - 7 / 8 * q := by linarith
      have h9 : T * (2 * κ - q) ≤ T * (2 - 7 / 8 * q) := mul_le_mul_of_nonneg_left h8 hT0.le
      have h10 : T = s / 2 + s * q / 24 := rfl
      have h11 : gain s = s * q / 4 := rfl
      rw [h10] at h9
      rw [h10, h11]
      nlinarith [mul_pos hs hq0, mul_pos (mul_pos hs hq0) hq0]

/-! ## 6.3 Length and area in the metric `|dz| / |z - x|` -/

/--
The metric `|dz|/|z - x|` on the annulus `r₁ < |z - x| < r₂`, pulled back by `E` from its domain
`S m`.
-/
noncomputable def W (E : ℂ → ℂ) (m : ℝ) (x : ℂ) (r₁ r₂ : ℝ) : ℂ → ℝ≥0∞ :=
  {z | z ∈ S m ∧ r₁ < ‖E z - x‖ ∧ ‖E z - x‖ < r₂}.indicator fun z =>
    ENNReal.ofReal (‖deriv E z‖ / ‖E z - x‖)

lemma isOpen_dom {E : ℂ → ℂ} {m : ℝ} (hE : ContinuousOn E (S m)) (x : ℂ) (r₁ r₂ : ℝ) :
    IsOpen {z | z ∈ S m ∧ r₁ < ‖E z - x‖ ∧ ‖E z - x‖ < r₂} :=
  (hE.sub continuousOn_const).norm.isOpen_inter_preimage (isOpen_S m)
    (isOpen_Ioo (a := r₁) (b := r₂))

lemma measurable_W {E : ℂ → ℂ} {m : ℝ} (hE : ContinuousOn E (S m)) (x : ℂ) (r₁ r₂ : ℝ) :
    Measurable (W E m x r₁ r₂) := by
  classical
  have h1 : Measurable ((S m).piecewise E 0) :=
    hE.measurable_piecewise continuousOn_const (isOpen_S m).measurableSet
  have h2 : W E m x r₁ r₂ = {z | z ∈ S m ∧ r₁ < ‖E z - x‖ ∧ ‖E z - x‖ < r₂}.indicator
      fun z => ENNReal.ofReal (‖deriv E z‖ / ‖(S m).piecewise E 0 z - x‖) := by
    refine indicator_congr fun z hz => ?_
    rw [piecewise_eq_of_mem _ _ _ hz.1]
  rw [h2]
  exact Measurable.indicator (((measurable_deriv E).norm.div (h1.sub_const x).norm).ennreal_ofReal)
    (isOpen_dom hE x r₁ r₂).measurableSet

lemma area_annulus {x : ℂ} {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₁ < r₂) :
    ∫⁻ w in {w : ℂ | r₁ < ‖w - x‖ ∧ ‖w - x‖ < r₂}, ENNReal.ofReal (1 / ‖w - x‖ ^ 2)
      ≤ ENNReal.ofReal (2 * π * Real.log (r₂ / r₁)) := by
  have hpi := Real.pi_pos
  have ho : IsOpen {w : ℂ | r₁ < ‖w - x‖ ∧ ‖w - x‖ < r₂} :=
    isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm
  have ho' : IsOpen {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := isOpen_Ioo.preimage continuous_norm
  rw [← lintegral_indicator ho.measurableSet]
  have e1 : ∀ w, {w : ℂ | r₁ < ‖w - x‖ ∧ ‖w - x‖ < r₂}.indicator (fun w => ENNReal.ofReal (1 / ‖w
      - x‖ ^ 2)) w
      = (fun u => {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}.indicator (fun w => ENNReal.ofReal (1 / ‖w‖ ^ 2))
          u) (w - x) :=
    fun w => rfl
  rw [lintegral_congr e1, lintegral_sub_right_eq_self, ← Complex.lintegral_comp_polarCoord_symm]
  have hT : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hR : MeasurableSet (Ioo r₁ r₂ ×ˢ Ioo (-π) π) := measurableSet_Ioo.prod measurableSet_Ioo
  calc _ ≤ ∫⁻ p in polarCoord.target, (Ioo r₁ r₂ ×ˢ Ioo (-π) π).indicator
        (fun p => ENNReal.ofReal (1 / p.1)) p := by
        refine setLIntegral_mono' hT fun p hp => ?_
        rw [polarCoord_target] at hp
        have hp1 : 0 < p.1 := hp.1
        have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
        by_cases hm : r₁ < p.1 ∧ p.1 < r₂
        · rw [indicator_of_mem (show Complex.polarCoord.symm p ∈ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} by
            rw [mem_ofPred_eq, hn]; exact hm), indicator_of_mem (show p ∈ Ioo r₁ r₂ ×ˢ Ioo (-π)
                π from ⟨hm, hp.2⟩),
            hn, smul_eq_mul, ← ENNReal.ofReal_mul hp1.le]
          refine le_of_eq ?_; congr 1; field_simp
        · rw [indicator_of_notMem (show Complex.polarCoord.symm p ∉ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} by
            rw [mem_ofPred_eq, hn]; exact hm)]; simp
    _ ≤ ∫⁻ p, (Ioo r₁ r₂ ×ˢ Ioo (-π) π).indicator (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1)) p :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ p in Ioo r₁ r₂ ×ˢ Ioo (-π) π, ENNReal.ofReal (1 / p.1) := lintegral_indicator hR _
    _ = ∫⁻ r in Ioo r₁ r₂, ∫⁻ _ in Ioo (-π) π, ENNReal.ofReal (1 / r) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
    _ = ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (2 * π * (1 / r)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        simp only [setLIntegral_const, Real.volume_Ioo]
        rw [mul_comm, ← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
    _ = ENNReal.ofReal (∫ r in Ioo r₁ r₂, 2 * π * (1 / r)) := by
        refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
        · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
          exact continuousOn_const.mul (continuousOn_const.div continuousOn_id fun r hr =>
              (h1.trans_le hr.1).ne')
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have := h1.trans hr.1
          positivity
    _ = _ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2.le,
          intervalIntegral.integral_const_mul, integral_one_div_of_pos h1 (h1.trans h2)]

/-- The period rectangle. -/
def Rc (m : ℝ) : Set ℂ := Ioo 0 1 ×ℂ Ioo 0 m

lemma area_W {E : ℂ → ℂ} {m : ℝ} (hE : DifferentiableOn ℂ E (S m)) (hi : InjOn E (Rc m))
    {x : ℂ} {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₁ < r₂) :
    ∫⁻ z in Rc m, W E m x r₁ r₂ z ^ 2 ≤ ENNReal.ofReal (2 * π * Real.log (r₂ / r₁)) :=
  by
  set P := {z | z ∈ S m ∧ r₁ < ‖E z - x‖ ∧ ‖E z - x‖ < r₂}
  have hP : IsOpen P := isOpen_dom hE.continuousOn x r₁ r₂
  have hR : IsOpen (Rc m) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hD : MeasurableSet (P ∩ Rc m) := (hP.inter hR).measurableSet
  have h :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD (f := E) (f' := fun s =>
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv E s)).restrictScalars ℝ)
      (fun s hs =>
        (((hE.differentiableAt
                  ((isOpen_S m).mem_nhds hs.1.1)).hasDerivAt.hasFDerivAt).restrictScalars
            ℝ).hasFDerivWithinAt)
      (hi.mono inter_subset_right) fun w => ENNReal.ofReal (1 / ‖w - x‖ ^ 2)
  have hsub : E '' (P ∩ Rc m) ⊆ {w : ℂ | r₁ < ‖w - x‖ ∧ ‖w - x‖ < r₂} := by
    rintro _ ⟨z, hz, rfl⟩; exact hz.1.2
  refine le_trans (le_of_eq ?_) ((lintegral_mono_set hsub).trans (area_annulus h1 h2))
  · rw [h]
    have e :
      ∀ z,
        W E m x r₁ r₂ z ^ 2 =
          P.indicator
            (fun z => ENNReal.ofReal (‖deriv E z‖ ^ 2) * ENNReal.ofReal (1 / ‖E z - x‖ ^ 2))
            z :=
      by
      intro z
      by_cases hz : z ∈ P
      · rw [W, indicator_of_mem hz, indicator_of_mem hz, ←
          ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · rw [W, indicator_of_notMem hz, indicator_of_notMem hz]; simp
    rw [lintegral_congr e, setLIntegral_indicator hP.measurableSet]
    exact lintegral_congr fun z => by rw [Cyl.abs_det_smulRight]

/--
A curve that meets every circle `|w - x| = t`, `r₁ < t < r₂`, has length at least `log (r₂/r₁)`.
-/
lemma log_le_length {γ γ' : ℝ → ℂ} {I : Set ℝ} (hI : MeasurableSet I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (γ' t) t) {x : ℂ} {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₁ < r₂)
    (hval : ∀ r ∈ Ioo r₁ r₂, ∃ t ∈ I, ‖γ t - x‖ = r) :
    ENNReal.ofReal (Real.log (r₂ / r₁)) ≤
      ∫⁻ t in I,
        {t | r₁ < ‖γ t - x‖ ∧ ‖γ t - x‖ < r₂}.indicator
          (fun t => ENNReal.ofReal (‖γ' t‖ / ‖γ t - x‖)) t :=
  by
  have hc : ContinuousOn (fun t => ‖γ t - x‖) I := fun t ht =>
    ((hγ t ht).continuousAt.sub continuousAt_const).norm.continuousWithinAt
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff'.1 hc (Ioo r₁ r₂) isOpen_Ioo
  set P := I ∩ {t | r₁ < ‖γ t - x‖ ∧ ‖γ t - x‖ < r₂} with hPdef
  have hP : MeasurableSet P :=
    by
    have : P = u ∩ I := by rw [← hu', inter_comm]; rfl
    rw [this]; exact hu.measurableSet.inter hI
  let f : ℝ → ℝ := fun t => Real.log (‖γ t - x‖ ^ 2) / 2
  let f' : ℝ → ℝ := fun t => 2 * inner ℝ (γ t - x) (γ' t) / ‖γ t - x‖ ^ 2 / 2
  have hf : ∀ t ∈ P, HasDerivAt f (f' t) t := fun t ht =>
    ((((hγ t ht.1).sub_const x).norm_sq).log (pow_pos (h1.trans ht.2.1) 2).ne').div_const 2
  have himg :=
    addHaar_image_le_lintegral_abs_det_fderiv volume hP (f := f) (f' := fun t =>
      ContinuousLinearMap.toSpanSingleton ℝ (f' t))
      (fun t ht => (hf t ht).hasFDerivAt.hasFDerivWithinAt)
  have hsub : Ioo (Real.log r₁) (Real.log r₂) ⊆ f '' P :=
    by
    intro y hy
    have hy1 : r₁ < Real.exp y := (Real.log_lt_iff_lt_exp h1).1 hy.1
    have hy2 : Real.exp y < r₂ := (Real.lt_log_iff_exp_lt (h1.trans h2)).1 hy.2
    obtain ⟨t, ht, hte⟩ := hval _ ⟨hy1, hy2⟩
    refine ⟨t, ⟨ht, by rw [mem_ofPred_eq, hte]; exact ⟨hy1, hy2⟩⟩, ?_⟩
    simp only [f]; rw [hte, Real.log_pow, Real.log_exp]; push_cast; ring
  have h3 := (measure_mono hsub).trans himg
  rw [Real.volume_Ioo, ← Real.log_div (h1.trans h2).ne' h1.ne'] at h3
  refine h3.trans ?_
  have hset :
    ∀ F : ℝ → ℝ≥0∞,
      ∫⁻ t in I, {t | r₁ < ‖γ t - x‖ ∧ ‖γ t - x‖ < r₂}.indicator F t = ∫⁻ t in P, F t :=
    by
    intro F
    rw [← lintegral_indicator hP, ← lintegral_indicator hI]
    refine lintegral_congr fun t => ?_
    by_cases h4 : t ∈ I
    · by_cases h5 : r₁ < ‖γ t - x‖ ∧ ‖γ t - x‖ < r₂
      · rw [indicator_of_mem h4, indicator_of_mem (show t ∈ P from ⟨h4, h5⟩),
          indicator_of_mem (show t ∈ {t | r₁ < ‖γ t - x‖ ∧ ‖γ t - x‖ < r₂} from h5)]
      · rw [indicator_of_mem h4, indicator_of_notMem (show t ∉ P from fun h => h5 h.2),
          indicator_of_notMem (show t ∉ {t | r₁ < ‖γ t - x‖ ∧ ‖γ t - x‖ < r₂} from h5)]
    · rw [indicator_of_notMem h4, indicator_of_notMem (show t ∉ P from fun h => h4 h.1)]
  rw [hset]
  refine setLIntegral_mono' hP fun t ht => ENNReal.ofReal_le_ofReal ?_
  have hn : 0 < ‖γ t - x‖ := h1.trans ht.2.1
  have hdet : |(ContinuousLinearMap.toSpanSingleton ℝ (f' t)).det| = |f' t| := by simp
  rw [hdet, abs_div, abs_div, abs_mul, abs_of_pos (pow_pos hn 2), abs_two]
  have := abs_real_inner_le_norm (γ t - x) (γ' t)
  calc
    _ = |inner ℝ (γ t - x) (γ' t)| / ‖γ t - x‖ ^ 2 := by ring
    _ ≤ (‖γ t - x‖ * ‖γ' t‖) / ‖γ t - x‖ ^ 2 := by gcongr
    _ = _ := by field_simp

/-- Cauchy-Schwarz on an interval of length `ℓ`. -/
lemma sq_le_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f) {I : Set ℝ} {ℓ L : ℝ} (hℓ : 0 < ℓ)
    (hL : 0 ≤ L)
    (hI : volume I = ENNReal.ofReal ℓ) (h : ENNReal.ofReal L ≤ ∫⁻ t in I, f t) :
    ENNReal.ofReal (L ^ 2 / ℓ) ≤ ∫⁻ t in I, f t ^ 2 := by
  set c := ENNReal.ofReal (L / ℓ)
  have hamgm : ∀ a b : ℝ≥0∞, 2 * a * b ≤ b ^ 2 + a ^ 2 := by
    intro a b
    rcases eq_or_ne a ∞ with rfl | ha
    · simp
    rcases eq_or_ne b ∞ with rfl | hb
    · simp
    lift a to NNReal using ha
    lift b to NNReal using hb
    norm_cast
    rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
  have h1 : 2 * c * ENNReal.ofReal L ≤ (∫⁻ t in I, f t ^ 2) + c ^ 2 * ENNReal.ofReal ℓ := by
    calc _ ≤ 2 * c * ∫⁻ t in I, f t := by gcongr
      _ = ∫⁻ t in I, 2 * c * f t := (lintegral_const_mul _ hf).symm
      _ ≤ ∫⁻ t in I, (f t ^ 2 + c ^ 2) := lintegral_mono fun t => hamgm _ _
      _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const, hI]
  have e1 : 2 * c * ENNReal.ofReal L = ENNReal.ofReal (L ^ 2 / ℓ) + ENNReal.ofReal (L ^ 2 / ℓ) := by
    simp only [c]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2
        by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have e2 : c ^ 2 * ENNReal.ofReal ℓ = ENNReal.ofReal (L ^ 2 / ℓ) := by
    simp only [c]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [e1, e2] at h1
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1

lemma fubini_x {f : ℂ → ℝ≥0∞} (hf : Measurable f) (m : ℝ) :
    ∫⁻ z in Rc m, f z = ∫⁻ y in Ioo 0 m, ∫⁻ x in Ioo (0 : ℝ) 1, f (x + y * I) := by
  have hpre : measurableEquivRealProd.symm ⁻¹' Rc m = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) m := by
    ext ⟨x, y⟩; simp [Rc, mem_reProdIm]
  rw [← volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
    measurableEquivRealProd.symm.measurableEmbedding, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_symm' (fun p => f (measurableEquivRealProd.symm p))
      (hf.comp measurableEquivRealProd.symm.measurable)]
  simp [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]

lemma fubini_y {f : ℂ → ℝ≥0∞} (hf : Measurable f) (m : ℝ) :
    ∫⁻ z in Rc m, f z = ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo 0 m, f (x + y * I) := by
  have hpre : measurableEquivRealProd.symm ⁻¹' Rc m = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) m := by
    ext ⟨x, y⟩; simp [Rc, mem_reProdIm]
  rw [← volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
    measurableEquivRealProd.symm.measurableEmbedding, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod (fun p => f (measurableEquivRealProd.symm p))
      (hf.comp measurableEquivRealProd.symm.measurable).aemeasurable]
  simp [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]

lemma hasDerivAt_hor {E : ℂ → ℂ} {m : ℝ} (hE : DifferentiableOn ℂ E (S m)) {x y : ℝ}
    (hy : 0 < y) (hy' : y < m) :
    HasDerivAt (fun x : ℝ => E (x + y * I)) (deriv E (x + y * I)) x :=
  by
  have h1 :=
    (hE.differentiableAt
        ((isOpen_S m).mem_nhds
          (show (x + y * I : ℂ) ∈ S m by
            simpa only [S, mem_ofPred_eq, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using
              And.intro hy hy'))).hasDerivAt
  have h2 : HasDerivAt (fun x : ℂ => x + y * I) 1 (x : ℂ) := (hasDerivAt_id _).add_const _
  simpa using (HasDerivAt.comp (x : ℂ) h1 h2).comp_ofReal

lemma hasDerivAt_ver {E : ℂ → ℂ} {m : ℝ} (hE : DifferentiableOn ℂ E (S m)) {x y : ℝ}
    (hy : 0 < y) (hy' : y < m) :
    HasDerivAt (fun y : ℝ => E (x + y * I)) (deriv E (x + y * I) * I) y :=
  by
  have h1 :=
    (hE.differentiableAt
        ((isOpen_S m).mem_nhds
          (show (x + y * I : ℂ) ∈ S m by
            simpa only [S, mem_ofPred_eq, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using
              And.intro hy hy'))).hasDerivAt
  have h2 : HasDerivAt (fun y : ℂ => x + y * I) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
  exact (HasDerivAt.comp (y : ℂ) h1 h2).comp_ofReal

/-- Length-area for the circles of the cylinder. -/
theorem log_le_of_circles {E : ℂ → ℂ} {m : ℝ} (hm : 0 < m) (hE : DifferentiableOn ℂ E (S m))
    (hi : InjOn E (Rc m)) {x : ℂ} {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₁ < r₂)
    (hper : ∀ z ∈ S m, E (z + 1) = E z)
    (hval : ∀ r ∈ Ioo r₁ r₂, ∀ y ∈ Ioo 0 m, ∃ z : ℂ, z.im = y ∧ ‖E z - x‖ = r) :
    Real.log (r₂ / r₁) ≤ 2 * π / m :=
  by
  set L := Real.log (r₂ / r₁)
  have hL : 0 < L := Real.log_pos ((one_lt_div h1).2 h2)
  have hW := measurable_W hE.continuousOn x r₁ r₂
  have hslice :
    ∀ y ∈ Ioo 0 m,
      ENNReal.ofReal (L ^ 2) ≤ ∫⁻ t in Ioo (0 : ℝ) 1, W E m x r₁ r₂ (t + y * I) ^ 2 :=
    by
    intro y hy
    have h3 :=
      log_le_length (I := Ioc (0 : ℝ) 1) measurableSet_Ioc (γ := fun t : ℝ => E (t + y * I))
        (γ' := fun t => deriv E (t + y * I)) (fun t _ => hasDerivAt_hor hE hy.1 hy.2) (x :=
        x) h1 h2
        (by
          intro r hr
          obtain ⟨z, hz, hzr⟩ := hval r hr y hy
          have hzS : z ∈ S m := by rw [S, mem_ofPred_eq, hz]; exact hy
          have h4 :=
            per_int (f := E) (c := 0) (fun z hz => by rw [hper z hz, add_zero]) hzS
              (1 - ⌈z.re⌉)
          refine ⟨z.re + (1 - ⌈z.re⌉ : ℤ), ⟨?_, ?_⟩, ?_⟩
          · push_cast; linarith [Int.ceil_lt_add_one z.re]
          · push_cast; linarith [Int.le_ceil z.re]
          · have e : ((z.re + (1 - ⌈z.re⌉ : ℤ) : ℝ) : ℂ) + y * I = z + (1 - ⌈z.re⌉ : ℤ) :=
              by
              have := re_add_im z
              rw [← hz]; push_cast; linear_combination this
            simp only [e, h4]; rw [← hzr]; simp)
    rw [← restrict_Ioo_eq_restrict_Ioc] at h3
    have h5 : Measurable fun t : ℝ => W E m x r₁ r₂ (t + y * I) := hW.comp (by fun_prop)
    have h6 :=
      sq_le_lintegral h5 (I := Ioo (0 : ℝ) 1) (ℓ := 1) one_pos hL.le (by simp)
        (h3.trans (le_of_eq ?_))
    · simpa using h6
    · refine lintegral_congr fun t => ?_
      have hS : (t + y * I : ℂ) ∈ S m := by
        simpa only [S, mem_ofPred_eq, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, mem_Ioo]
          using hy
      by_cases h7 : r₁ < ‖E (t + y * I) - x‖ ∧ ‖E (t + y * I) - x‖ < r₂
      · rw [W, indicator_of_mem (by exact h7), indicator_of_mem (show _ ∧ _ from ⟨hS, h7⟩)]
      · rw [W, indicator_of_notMem (by exact h7),
          indicator_of_notMem (by exact fun h => h7 h.2)]
  have h8 : ENNReal.ofReal (m * L ^ 2) ≤ ENNReal.ofReal (2 * π * L) :=
    by
    refine le_trans ?_ (area_W hE hi (x := x) h1 h2)
    rw [fubini_x (hW.pow_const 2)]
    calc
      _ = ∫⁻ _ in Ioo (0 : ℝ) m, ENNReal.ofReal (L ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
          ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hslice
  rw [ENNReal.ofReal_le_ofReal_iff (by have := Real.pi_pos; positivity)] at h8
  rw [le_div_iff₀ hm]
  have h9 : L * (L * m) ≤ L * (2 * π) := by linarith
  exact le_of_mul_le_mul_left h9 hL

/-- Length-area for the vertical segments of the cylinder. -/
theorem log_le_of_segments {E : ℂ → ℂ} {m : ℝ} (hm : 0 < m)
    (hE : DifferentiableOn ℂ E (S m)) (hi : InjOn E (Rc m)) {x : ℂ} {r₁ r₂ : ℝ}
    (h1 : 0 < r₁) (h2 : r₁ < r₂)
    (hval : ∀ r ∈ Ioo r₁ r₂, ∀ t : ℝ, ∃ y ∈ Ioo 0 m, ‖E (t + y * I) - x‖ = r) :
    Real.log (r₂ / r₁) ≤ 2 * π * m :=
  by
  set L := Real.log (r₂ / r₁)
  have hL : 0 < L := Real.log_pos ((one_lt_div h1).2 h2)
  have hW := measurable_W hE.continuousOn x r₁ r₂
  have hslice :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (L ^ 2 / m) ≤ ∫⁻ y in Ioo (0 : ℝ) m, W E m x r₁ r₂ (t + y * I) ^ 2 :=
    by
    intro t _
    have h3 :=
      log_le_length (I := Ioo (0 : ℝ) m) measurableSet_Ioo (γ := fun y : ℝ => E (t + y * I))
        (γ' := fun y => deriv E (t + y * I) * I) (fun y hy => hasDerivAt_ver hE hy.1 hy.2)
        (x := x) h1 h2 fun r hr => hval r hr t
    have h5 : Measurable fun y : ℝ => W E m x r₁ r₂ (t + y * I) := hW.comp (by fun_prop)
    refine
      sq_le_lintegral h5 (I := Ioo (0 : ℝ) m) hm hL.le (by simp) (h3.trans (le_of_eq ?_))
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have hS : (t + y * I : ℂ) ∈ S m := by
        simpa only [S, mem_ofPred_eq, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add, mem_Ioo]
          using hy
    by_cases h7 : r₁ < ‖E (t + y * I) - x‖ ∧ ‖E (t + y * I) - x‖ < r₂
    · simp only [W]
      rw [indicator_of_mem (by exact h7), indicator_of_mem (show _ ∧ _ from ⟨hS, h7⟩)]; simp
    · simp only [W]
      rw [indicator_of_notMem (by exact h7), indicator_of_notMem (by exact fun h => h7 h.2)]
  have h8 : ENNReal.ofReal (L ^ 2 / m) ≤ ENNReal.ofReal (2 * π * L) :=
    by
    refine le_trans ?_ (area_W hE hi (x := x) h1 h2)
    rw [fubini_y (hW.pow_const 2)]
    calc
      _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (L ^ 2 / m) := by simp
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hslice
  rw [ENNReal.ofReal_le_ofReal_iff (by have := Real.pi_pos; positivity),
    div_le_iff₀ hm] at h8
  have h9 : L * L ≤ L * (2 * π * m) := by linarith
  exact le_of_mul_le_mul_left h9 hL

/-! ### Moduli of ring domains -/

/-- `E` embeds the cylinder `A_m` holomorphically in `A` (`E` is given on the strip `S m`). -/
structure Emb (E : ℂ → ℂ) (m : ℝ) (A : Set ℂ) : Prop where
  diff : DifferentiableOn ℂ E (S m)
  period : ∀ z ∈ S m, E (z + 1) = E z
  inj : ∀ z ∈ S m, ∀ w ∈ S m, E z = E w → ∃ n : ℤ, w = z + n
  maps : MapsTo E (S m) A

/-- `mod A = m`: the ring domain `A` is conformally the cylinder `A_m`. -/
def IsMod (A : Set ℂ) (m : ℝ) : Prop := 0 < m ∧ ∃ E, Emb E m A ∧ E '' S m = A

/-- The circle of height `y`. -/
def lvl (E : ℂ → ℂ) (y : ℝ) : Set ℂ := E '' {z | z.im = y}

/-- `γ` separates `K` from the complement of `V`. -/
def Sep (K V γ : Set ℂ) : Prop := ∀ a ∈ K, ∀ b ∉ V, b ∉ connectedComponentIn γᶜ a

/--
`mod (V \ K) ≥ μ`, for `K ⊂ V`: a cylinder of modulus `μ` embeds holomorphically in `V \ K` and
separates `K` from the
complement of `V`. (For a ring domain this is equivalent to the inequality of moduli, by
monotonicity; the direction
used here is `modGE_of_isMod`.) -/
def ModGE (V K : Set ℂ) (μ : ℝ) : Prop :=
  ∃ E, Emb E μ (V \ K) ∧ ∀ y ∈ Ioo 0 μ, Sep K V (lvl E y)

lemma Emb.injOn {E : ℂ → ℂ} {m : ℝ} {A : Set ℂ} (h : Emb E m A) : InjOn E (Rc m) := by
  intro z hz w hw hzw
  obtain ⟨n, hn⟩ := h.inj z hz.2 w hw.2 hzw
  have h1 := congrArg Complex.re hn
  simp at h1
  have h2 := hz.1; have h3 := hw.1
  simp only [mem_preimage, mem_Ioo] at h2 h3
  have a1 : (n : ℝ) < 1 := by linarith
  have a2 : (-1 : ℝ) < n := by linarith
  have a3 : n < 1 := by exact_mod_cast a1
  have a4 : -1 < n := by exact_mod_cast a2
  obtain rfl : n = 0 := by omega
  simpa using hn.symm

lemma Emb.mono {E : ℂ → ℂ} {m m' : ℝ} {A : Set ℂ} (h : Emb E m A) (hm : m' ≤ m) : Emb E m' A :=
  ⟨h.diff.mono (S_mono hm), fun z hz => h.period z (S_mono hm hz),
    fun z hz w hw => h.inj z (S_mono hm hz) w (S_mono hm hw), h.maps.mono_left (S_mono hm)⟩

lemma ModGE.mono {V K : Set ℂ} {μ μ' : ℝ} (h : ModGE V K μ) (hμ : μ' ≤ μ) : ModGE V K μ' := by
  obtain ⟨E, h1, h2⟩ := h
  exact ⟨E, h1.mono hμ, fun y hy => h2 y ⟨hy.1, hy.2.trans_le hμ⟩⟩

lemma sep_of_open {A B γ K V : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcov : γᶜ ⊆ A ∪ B) (hK : K ⊆ A) (hV : Vᶜ ⊆ B) (hKγ : Disjoint K γ) : Sep K V γ := by
  intro a ha b hb hmem
  have h1 := isPreconnected_connectedComponentIn.subset_or_subset hA hB hAB
    ((connectedComponentIn_subset γᶜ a).trans hcov)
  have ha' : a ∈ connectedComponentIn γᶜ a := mem_connectedComponentIn (disjoint_left.1 hKγ ha)
  rcases h1 with h1 | h1
  · exact disjoint_left.1 hAB (h1 hmem) (hV hb)
  · exact disjoint_left.1 hAB (hK ha) (h1 ha')

lemma isPreconnected_lvl {E : ℂ → ℂ} {m y : ℝ} (hE : ContinuousOn E (S m))
    (hy : y ∈ Ioo 0 m) : IsPreconnected (lvl E y) :=
  by
  refine
    IsPreconnected.image ?_ E
      (hE.mono fun z (hz : z.im = y) => by rw [S, mem_ofPred_eq, hz]; exact hy)
  exact ((convex_singleton y).linear_preimage Complex.imLm).isPreconnected

/-- **Lemma 6.5** with `mod (V \ K) ≥ μ` in the sense of `ModGE`. Neither simple connectivity of
`V` nor fullness of `K`
is needed. -/
theorem circle_estimate {V K : Set ℂ} (hV : Bornology.IsBounded V) (hKV : K ⊆ V) (hK :
    IsPreconnected K) {μ : ℝ}
    (hμ : 0 < μ) (h : ModGE V K μ) {x y : ℂ} (hx : x ∈ K) (hy : y ∉ V) :
    1 / 2 * Real.exp (-(2 * π / μ)) * diam K ≤ ‖y - x‖ := by
  obtain ⟨E, hE, hsep⟩ := h
  by_contra! hlt
  have hd : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hy (h ▸ hKV hx))
  set R := diam K / 2
  have he : Real.exp (-(2 * π / μ)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < 2 * π / μ := by positivity
    linarith)
  have hlt' : ‖y - x‖ < Real.exp (-(2 * π / μ)) * R := by simp only [R]; linarith
  have hR0 : 0 < R := by
    by_contra! h0
    nlinarith [Real.exp_pos (-(2 * π / μ))]
  have hdR : ‖y - x‖ < R := hlt'.trans_le (mul_le_of_le_one_left hR0.le he)
  have key := log_le_of_circles hμ hE.diff hE.injOn (x := x) hd hdR hE.period (by
    intro r hr y₀ hy₀
    have hr0 : 0 < r := hd.trans hr.1
    by_contra! hno
    set γ := lvl E y₀
    have hγ : ∀ w ∈ γ, ‖w - x‖ ≠ r := by rintro _ ⟨z, hz, rfl⟩; exact hno z hz
    -- the circle meets `K`
    obtain ⟨p, hp, hpr⟩ : ∃ p ∈ K, r ≤ ‖p - x‖ := by
      by_contra! hall
      have h1 : diam K ≤ 2 * r :=
        (diam_mono (fun p hp => by rw [mem_ball, dist_eq_norm]; exact hall p hp)
          isBounded_ball).trans (diam_ball hr0.le)
      have := hr.2; simp only [R] at this; linarith
    obtain ⟨a, ha, har⟩ := hK.intermediate_value hx hp (f := fun p => ‖p - x‖) (by fun_prop)
      (show r ∈ Icc _ _ from ⟨by simpa using hr0.le, hpr⟩)
    simp only at har
    have hγc : γ ⊆ ball x r ∪ (closedBall x r)ᶜ := fun w hw => by
      rcases lt_or_gt_of_ne (hγ w hw) with h | h
      · left; rwa [mem_ball, dist_eq_norm]
      · right; rw [mem_compl_iff, mem_closedBall, dist_eq_norm]; exact not_le.2 h
    rcases (isPreconnected_lvl hE.diff.continuousOn hy₀).subset_or_subset isOpen_ball
        isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) hγc with h1 | h1
    · -- the exterior of the disk joins `K` to infinity
      obtain ⟨ρ, hρ⟩ := hV.subset_ball x
      have hmem : x + (max ρ r : ℝ) ∈ (ball x r)ᶜ := by
        simp [mem_ball, dist_eq_norm, abs_of_pos (hr0.trans_le (le_max_right ρ r))]
      have hout : x + (max ρ r : ℝ) ∉ V := fun h => by
        have := hρ h
        simp [mem_ball, dist_eq_norm, abs_of_pos (hr0.trans_le (le_max_right ρ r))] at this
      refine hsep y₀ hy₀ a ha _ hout ((Sides.compl_ball x hr0).subset_connectedComponentIn ?_ ?_
          hmem)
      · simp [mem_ball, dist_eq_norm, har]
      · exact compl_subset_compl.2 h1
    · -- the disk joins `K` to `y`
      refine hsep y₀ hy₀ a ha y hy ((convex_closedBall x
          r).isPreconnected.subset_connectedComponentIn ?_ ?_ ?_)
      · simp [mem_closedBall, dist_eq_norm, har]
      · exact subset_compl_comm.1 h1
      · rw [mem_closedBall, dist_eq_norm]; exact hr.1.le)
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hd] at key
  have h1 : Real.exp (-(2 * π / μ)) * R ≤ Real.exp (-(2 * π / μ)) * (Real.exp (2 * π / μ)
      * ‖y - x‖) := by gcongr
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
  linarith

lemma exists_rect {z : ℂ} : ∃ n : ℤ, (z + n).re ∈ Icc (0 : ℝ) 1 ∧ (z + n).im = z.im := by
  refine ⟨-⌊z.re⌋, ?_, by simp⟩
  have := Int.floor_le z.re
  have := Int.lt_floor_add_one z.re
  constructor <;> simp <;> linarith

lemma per_eq {E : ℂ → ℂ} {m : ℝ} (hE : ∀ z ∈ S m, E (z + 1) = E z) {z : ℂ} (hz : z ∈ S m) (n : ℤ) :
    E (z + n) = E z := by
  have := per_int (f := E) (c := 0) (fun z hz => by rw [hE z hz, add_zero]) hz n
  simpa using this

/-- The closed sub-cylinder `a ≤ Im z ≤ b` has compact image. -/
lemma compact_band {E : ℂ → ℂ} {m a b : ℝ} (hc : ContinuousOn E (S m))
    (hp : ∀ z ∈ S m, E (z + 1) = E z) (ha : 0 < a) (hb : b < m) :
    IsCompact (E '' {z | a ≤ z.im ∧ z.im ≤ b}) :=
  by
  have h1 : E '' {z | a ≤ z.im ∧ z.im ≤ b} = E '' (Icc (0 : ℝ) 1 ×ℂ Icc a b) :=
    by
    refine Subset.antisymm ?_ (image_mono fun z hz => hz.2)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, hn1, hn2⟩ := exists_rect (z := z)
    exact
      ⟨z + n, ⟨hn1, by rw [mem_preimage, hn2]; exact hz⟩,
        per_eq hp ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩ n⟩
  rw [h1]
  exact
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
      (hc.mono fun z hz => ⟨ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩)

lemma isPreconnected_band {E : ℂ → ℂ} {m : ℝ} (hc : ContinuousOn E (S m)) {I : Set ℝ}
    (hI : Convex ℝ I) (hIm : I ⊆ Ioo 0 m) : IsPreconnected (E '' (im ⁻¹' I)) :=
  ((hI.linear_preimage Complex.imLm).isPreconnected).image E (hc.mono fun _ hz => hIm hz)

private lemma Emb.isOpen_band {E : ℂ → ℂ} {m : ℝ} {A : Set ℂ} (hE : Emb E m A)
    (I : Set ℝ) (hI : IsOpen I) (hIm : I ⊆ Ioo 0 m) : IsOpen (E '' (im ⁻¹' I)) := by
  have ho : IsOpen (im ⁻¹' I : Set ℂ) := hI.preimage continuous_im
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have hzS : z ∈ S m := hIm hz
  have han : AnalyticAt ℂ E z := hE.diff.analyticAt ((isOpen_S m).mem_nhds hzS)
  rcases han.eventually_constant_or_nhds_le_map_nhds with h1 | h1
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and ((isOpen_S m).mem_nhds
        hzS))
    have hw : z + (min (r / 2) (1 / 2) : ℝ) ∈ ball z r := by
      have : 0 < min (r / 2) (1 / 2) := by positivity
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg
          this.le]
      exact (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨n, hn⟩ := hE.inj _ hzS _ (hball _ hw).2 (hball _ hw).1.symm
    have h2 := congrArg Complex.re hn
    simp only [add_re, ofReal_re, intCast_re, add_right_inj] at h2
    have h3 : (0 : ℝ) < n := by rw [← h2]; positivity
    have h4 : (n : ℝ) < 1 := by rw [← h2]; exact (min_le_right _ _).trans_lt (by norm_num)
    have h5 : 0 < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    omega
  · exact h1 (image_mem_map (ho.mem_nhds hz))

/-- A uniformization of `V \ K` separates `K` from the complement of `V`. -/
theorem modGE_of_isMod {V K : Set ℂ} (hVo : IsOpen V) (hV : Bornology.IsBounded V) (hKV : K ⊆ V)
    (hKc : IsCompact K)
    (hK : IsConnected K) {m : ℝ} (h : IsMod (V \ K) m) : ModGE V K m := by
  obtain ⟨hm, E, hE, hon⟩ := h
  have hEc := hE.diff.continuousOn
  -- a shell between `K` and the complement of `V`
  obtain ⟨O, hOo, hKO, hOV, hOc⟩ := exists_open_between_and_isCompact_closure hKc hVo hKV
  have hopen := hE.isOpen_band
  -- both ends avoid the shell
  obtain ⟨ε, hε, hεm, hεC⟩ : ∃ ε > 0, ε < m / 2 ∧ ∀ z ∈ S m, (z.im < ε ∨ m - ε < z.im)
      → E z ∉ closure O \ O := by
    have hC : IsCompact (closure O \ O) := hOc.diff hOo
    have hCs : closure O \ O ⊆ V \ K := fun p hp => ⟨hOV hp.1, fun h => hp.2 (hKO h)⟩
    let U : ℕ → Set ℂ := fun n => E '' (im ⁻¹' Ioo (m / (n + 3)) (m - m / (n + 3)))
    have hUo : ∀ n, IsOpen (U n) := fun n => hopen _ isOpen_Ioo fun x hx => by
      have : 0 < m / (n + 3) := by positivity
      exact ⟨this.trans hx.1, by linarith [hx.2]⟩
    have hmono : Monotone U := by
      intro a b hab
      refine image_mono (preimage_mono ?_)
      have : m / (b + 3) ≤ m / (a + 3) := by gcongr
      exact Ioo_subset_Ioo this (by linarith)
    have hcov : closure O \ O ⊆ ⋃ n, U n := by
      intro p hp
      obtain ⟨z, hz, rfl⟩ := hon.symm.subset (hCs hp)
      have hpos : 0 < min z.im (m - z.im) := lt_min hz.1 (by linarith [hz.2])
      obtain ⟨n, hn⟩ := exists_nat_gt (m / min z.im (m - z.im))
      rw [div_lt_iff₀ hpos] at hn
      refine mem_iUnion.2 ⟨n, z, ?_, rfl⟩
      have h1 : m / (n + 3) < min z.im (m - z.im) := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      exact ⟨h1.trans_le (min_le_left _ _), by linarith [h1.trans_le (min_le_right _ _)]⟩
    obtain ⟨n, hn⟩ := hC.elim_directed_cover U hUo hcov hmono.directed_le
    refine ⟨m / (n + 3), by positivity, by gcongr; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)],
        fun z hz hor hp => ?_⟩
    obtain ⟨w, hw, hwz⟩ := hn hp
    have h0 : 0 < m / ((n : ℝ) + 3) := by positivity
    obtain ⟨k, rfl⟩ := hE.inj w ⟨h0.trans hw.1, by linarith [hw.2]⟩ z hz hwz
    have hw1 := hw.1; have hw2 := hw.2
    simp only [add_im, intCast_im, add_zero] at hor
    rcases hor with h | h <;> linarith
  have hside : ∀ I : Set ℝ, Convex ℝ I → I ⊆ Ioo 0 m → (∀ x ∈ I, x < ε ∨ m - ε < x) →
      E '' (im ⁻¹' I) ⊆ O ∨ E '' (im ⁻¹' I) ⊆ (closure O)ᶜ := by
    intro I hI hIm hIe
    refine (isPreconnected_band hEc hI hIm).subset_or_subset hOo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases h1 : E z ∈ closure O
    · left; by_contra h2; exact hεC z (hIm hz) (hIe _ hz) ⟨h1, h2⟩
    · right; exact h1
  have hlow := hside (Ioo 0 ε) (convex_Ioo _ _) (Ioo_subset_Ioo_right (by linarith))
      fun x hx => .inl hx.2
  have hup := hside (Ioo (m - ε) m) (convex_Ioo _ _) (Ioo_subset_Ioo_left (by linarith))
      fun x hx => .inr hx.1
  -- the main case: the lower end is at `K`
  have main : ∀ E : ℂ → ℂ, Emb E m (V \ K) → E '' S m = V \ K →
      (∀ I : Set ℝ, IsOpen I → I ⊆ Ioo 0 m → IsOpen (E '' (im ⁻¹' I))) →
      E '' (im ⁻¹' Ioo 0 ε) ⊆ O → E '' (im ⁻¹' Ioo (m - ε) m) ⊆ (closure O)ᶜ →
      ∀ y ∈ Ioo 0 m, Sep K V (lvl E y) := by
    clear hon hEc hopen hεC hside hlow hup hE E
    intro E hE hon hopen hlow hup y hy
    have hEc := hE.diff.continuousOn
    have hA : IsOpen (K ∪ E '' (im ⁻¹' Ioo 0 y)) := by
      have hM := (compact_band (b := m - ε / 2) hEc hE.period hy.1 (by linarith)).isClosed
      have h1 : K ∪ E '' (im ⁻¹' Ioo 0 y) = (O ∩ (E '' {z | y ≤ z.im ∧ z.im ≤ m - ε / 2})ᶜ)
          ∪ E '' (im ⁻¹' Ioo 0 y) := by
        refine Subset.antisymm (union_subset_union_left _ fun p hp => ⟨hKO hp, ?_⟩)
            (union_subset ?_ subset_union_right)
        · rintro ⟨z, hz, rfl⟩
          exact (hE.maps ⟨hy.1.trans_le hz.1, by linarith [hz.2]⟩).2 hp
        · rintro p ⟨hpO, hpM⟩
          by_cases hpK : p ∈ K
          · exact .inl hpK
          obtain ⟨z, hz, rfl⟩ := hon.symm.subset (show p ∈ V \ K from ⟨hOV (subset_closure hpO),
              hpK⟩)
          rcases lt_or_ge z.im y with h2 | h2
          · exact .inr ⟨z, ⟨hz.1, h2⟩, rfl⟩
          · exfalso
            rcases le_or_gt z.im (m - ε / 2) with h3 | h3
            · exact hpM ⟨z, ⟨h2, h3⟩, rfl⟩
            · exact hup ⟨z, ⟨by linarith, hz.2⟩, rfl⟩ (subset_closure hpO)
      rw [h1]
      exact (hOo.inter hM.isOpen_compl).union (hopen _ isOpen_Ioo (Ioo_subset_Ioo_right hy.2.le))
    have hB : IsOpen (Vᶜ ∪ E '' (im ⁻¹' Ioo y m)) := by
      have hM := (compact_band (a := ε / 2) hEc hE.period (by linarith) hy.2).isClosed
      have h1 : Vᶜ ∪ E '' (im ⁻¹' Ioo y m) =
          ((closure O)ᶜ ∩ (E '' {z | ε / 2 ≤ z.im ∧ z.im ≤ y})ᶜ) ∪ E '' (im ⁻¹' Ioo y m) := by
        refine Subset.antisymm (union_subset_union_left _ fun p hp => ⟨fun h => hp (hOV h), ?_⟩)
          (union_subset ?_ subset_union_right)
        · rintro ⟨z, hz, rfl⟩
          exact hp (hE.maps ⟨by linarith [hz.1], hz.2.trans_lt hy.2⟩).1
        · rintro p ⟨hpO, hpM⟩
          by_cases hpV : p ∈ V
          · obtain ⟨z, hz, rfl⟩ := hon.symm.subset (show p ∈ V \ K from ⟨hpV, fun h => hpO
              (subset_closure (hKO h))⟩)
            rcases lt_or_ge y z.im with h2 | h2
            · exact .inr ⟨z, ⟨h2, hz.2⟩, rfl⟩
            · exfalso
              rcases le_or_gt (ε / 2) z.im with h3 | h3
              · exact hpM ⟨z, ⟨h3, h2⟩, rfl⟩
              · exact hpO (subset_closure (hlow ⟨z, ⟨hz.1, by linarith⟩, rfl⟩))
          · exact .inl hpV
      rw [h1]
      exact (isClosed_closure.isOpen_compl.inter hM.isOpen_compl).union
        (hopen _ isOpen_Ioo (Ioo_subset_Ioo_left hy.1.le))
    refine sep_of_open hA hB ?_ ?_ subset_union_left subset_union_left ?_
    · rw [disjoint_left]
      rintro p (hp | ⟨z, hz, rfl⟩) (hq | ⟨w, hw, hwz⟩)
      · exact hq (hKV hp)
      · exact (hE.maps ⟨hy.1.trans hw.1, hw.2⟩).2 (hwz ▸ hp)
      · exact hq (hE.maps ⟨hz.1, hz.2.trans hy.2⟩).1
      · obtain ⟨n, rfl⟩ := hE.inj w ⟨hy.1.trans hw.1, hw.2⟩ z ⟨hz.1, hz.2.trans hy.2⟩ hwz
        have h1 := hz.2; have h2 := hw.1
        simp at h1; linarith
    · intro p hp
      by_cases hpV : p ∈ V
      · by_cases hpK : p ∈ K
        · exact .inl (.inl hpK)
        obtain ⟨z, hz, rfl⟩ := hon.symm.subset (show p ∈ V \ K from ⟨hpV, hpK⟩)
        rcases lt_trichotomy z.im y with h1 | h1 | h1
        · exact .inl (.inr ⟨z, ⟨hz.1, h1⟩, rfl⟩)
        · exact absurd ⟨z, h1, rfl⟩ hp
        · exact .inr (.inr ⟨z, ⟨h1, hz.2⟩, rfl⟩)
      · exact .inr (.inl hpV)
    · rw [disjoint_right]
      rintro _ ⟨z, hz, rfl⟩ h1
      exact (hE.maps (show z ∈ S m by rw [S, mem_ofPred_eq, show z.im = y from hz]; exact hy)).2 h1
  -- the compact middle part cannot reach both `K` and the complement of `V`
  set M := E '' {z | ε / 2 ≤ z.im ∧ z.im ≤ m - ε / 2} with hMdef
  have hMc : IsCompact M := compact_band hEc hE.period (by linarith) (by linarith)
  have hMV : M ⊆ V \ K := by
    rintro _ ⟨z, hz, rfl⟩; exact hE.maps ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsplit : ∀ p ∈ V \ K, p ∈ M ∨ p ∈ E '' (im ⁻¹' Ioo 0 ε) ∨ p ∈ E '' (im ⁻¹' Ioo (m - ε) m)
      := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := hon.symm.subset hp
    rcases lt_or_ge z.im (ε / 2) with h1 | h1
    · exact .inr (.inl ⟨z, ⟨hz.1, by linarith⟩, rfl⟩)
    · rcases le_or_gt z.im (m - ε / 2) with h2 | h2
      · exact .inl ⟨z, ⟨h1, h2⟩, rfl⟩
      · exact .inr (.inr ⟨z, ⟨by linarith, hz.2⟩, rfl⟩)
  have hclopen : ∀ s : Set ℂ, IsClopen s → s.Nonempty → s ≠ univ → False := fun s hs hn hu => by
    rcases isClopen_iff.1 hs with h | h
    · exact hn.ne_empty h
    · exact hu h
  have hVu : ∀ s ⊆ V, s ≠ univ := by
    rintro s hs rfl
    exact NormedSpace.unbounded_univ ℝ ℂ (hV.subset hs)
  rcases hlow with h1 | h1 <;> rcases hup with h2 | h2
  · exfalso
    have : V = closure O ∪ M := by
      refine Subset.antisymm (fun p hp => ?_) (union_subset hOV (hMV.trans sdiff_subset))
      by_cases hpK : p ∈ K
      · exact .inl (subset_closure (hKO hpK))
      · rcases hsplit p ⟨hp, hpK⟩ with h | h | h
        · exact .inr h
        · exact .inl (subset_closure (h1 h))
        · exact .inl (subset_closure (h2 h))
    exact hclopen V ⟨this ▸ (hOc.union hMc).isClosed, hVo⟩ (hK.nonempty.mono hKV) (hVu V subset_rfl)
  · exact ⟨E, hE, main E hE hon hopen h1 h2⟩
  · -- turn the cylinder upside down
    let r : ℂ → ℂ := fun z => m * I - z
    have hrS : ∀ z, r z ∈ S m ↔ z ∈ S m := fun z => by
      simp only [r, S, mem_ofPred_eq, sub_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hrr : ∀ z, r (r z) = z := fun z => by simp [r]
    have him : ∀ z, (r z).im = m - z.im := fun z => by simp [r]
    have himg : ∀ I : Set ℝ, (E ∘ r) '' (im ⁻¹' I) = E '' (im ⁻¹' ((fun x => m - x) ⁻¹' I)) := by
      intro I; ext p; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨r z, by simpa [him] using hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨r z, by simpa [him] using hz, by simp [hrr]⟩
    have hE' : Emb (E ∘ r) m (V \ K) := by
      refine ⟨hE.diff.comp (by fun_prop) fun z hz => (hrS z).2 hz, fun z hz => ?_,
          fun z hz w hw h => ?_,
        fun z hz => hE.maps ((hrS z).2 hz)⟩
      · have := per_eq hE.period ((hrS z).2 hz) (-1)
        simp only [Function.comp]; rw [← this]; congr 1; simp [r]; ring
      · obtain ⟨n, hn⟩ := hE.inj _ ((hrS z).2 hz) _ ((hrS w).2 hw) h
        refine ⟨-n, ?_⟩
        simp only [r] at hn; push_cast; linear_combination -hn
    refine ⟨E ∘ r, hE', main _ hE' ?_ ?_ ?_ ?_⟩
    · rw [← hon]; have := himg (Ioo 0 m)
      have e : (fun x => m - x) ⁻¹' Ioo 0 m = Ioo 0 m := by simp
      rw [e] at this; exact this
    · intro I hI hIm
      rw [himg]
      exact hopen _ (hI.preimage (by fun_prop)) fun x hx => by
        have := hIm hx; exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · rw [himg]; have e : (fun x => m - x) ⁻¹' Ioo 0 ε = Ioo (m - ε) m := by simp
      rw [e]; exact h2
    · rw [himg]; have e : (fun x => m - x) ⁻¹' Ioo (m - ε) m = Ioo 0 ε := by simp
      rw [e]; exact h1
  · exfalso
    have : K = O ∩ Mᶜ := by
      refine Subset.antisymm (fun p hp => ⟨hKO hp, fun h => (hMV h).2 hp⟩) fun p hp => ?_
      by_contra hpK
      rcases hsplit p ⟨hOV (subset_closure hp.1), hpK⟩ with h | h | h
      · exact hp.2 h
      · exact h1 h (subset_closure hp.1)
      · exact h2 h (subset_closure hp.1)
    exact hclopen K ⟨hKc.isClosed, this ▸ hOo.inter hMc.isClosed.isOpen_compl⟩ hK.nonempty (hVu K
        hKV)

/--
**Lemma 6.5** (circle estimate), as in the paper: `V` a bounded domain, `K ⊂ V` a continuum, `mod
(V \ K) = m ≥ μ > 0`;
then `dist (K, ℂ \ V) ≥ (1/2) e^{-2π/μ} diam K`. The paper also has `V` simply connected and `K`
full, which makes `V \ K`
a ring domain; here this is contained in `IsMod`. -/
theorem lemma_6_5 {V K : Set ℂ} (hVo : IsOpen V) (hV : Bornology.IsBounded V) (hKV : K ⊆ V)
    (hKc : IsCompact K) (hK : IsConnected K) {m μ : ℝ} (hμ : 0 < μ) (hm : μ ≤ m)
    (h : IsMod (V \ K) m) :
    ∀ x ∈ K, ∀ y ∉ V, 1 / 2 * Real.exp (-(2 * π / μ)) * diam K ≤ dist x y :=
  by
  intro x hx y hy
  rw [dist_comm, dist_eq_norm]
  exact
    circle_estimate hV hKV hK.isPreconnected hμ
      ((modGE_of_isMod hVo hV hKV hKc hK h).mono hm) hx hy

/-! ## 6.2 Collars -/

/--
`ρ`, on the strip `S H`, is an annular collar around the continuum `K`, with `K` at its lower end.
-/
structure Collar (K : Set ℂ) (ρ : ℂ → ℂ) (H : ℝ) : Prop where
  compact : IsCompact K
  conn : IsConnected K
  cont : ContinuousOn ρ (S H)
  opn : ∀ O ⊆ S H, IsOpen O → IsOpen (ρ '' O)
  period : ∀ z ∈ S H, ρ (z + 1) = ρ z
  inj : ∀ z ∈ S H, ∀ w ∈ S H, ρ z = ρ w → ∃ n : ℤ, w = z + n
  avoid : ∀ z ∈ S H, ρ z ∉ K
  nhd : ∀ t, 0 < t → t < H → IsOpen (K ∪ ρ '' S t)
  low : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S H, z.im < ε → ρ z ∈ O

/-- The disk bounded by the circle of height `t`. -/
def D (K : Set ℂ) (ρ : ℂ → ℂ) (t : ℝ) : Set ℂ := K ∪ ρ '' S t

/-- The closed disk. -/
def Dc (K : Set ℂ) (ρ : ℂ → ℂ) (t : ℝ) : Set ℂ := K ∪ ρ '' {z | 0 < z.im ∧ z.im ≤ t}

lemma D_mono {K : Set ℂ} {ρ : ℂ → ℂ} {t t' : ℝ} (h : t ≤ t') : D K ρ t ⊆ D K ρ t' :=
  union_subset_union_right _ (image_mono (S_mono h))

lemma Dc_subset_D {K : Set ℂ} {ρ : ℂ → ℂ} {t t' : ℝ} (h : t < t') : Dc K ρ t ⊆ D K ρ t' :=
  union_subset_union_right _ (image_mono fun _ hz => ⟨hz.1, hz.2.trans_lt h⟩)

lemma D_subset_Dc {K : Set ℂ} {ρ : ℂ → ℂ} {t : ℝ} : D K ρ t ⊆ Dc K ρ t :=
  union_subset_union_right _ (image_mono fun _ hz => ⟨hz.1, hz.2.le⟩)

/--
A disk in the plane: open, connected, with connected complement. (For a bounded set this means
simply connected.)
-/
def IsDisk (V : Set ℂ) : Prop :=
  IsOpen V ∧ IsConnected V ∧ IsPreconnected Vᶜ

namespace Collar
variable {K : Set ℂ} {ρ : ℂ → ℂ} {H : ℝ} (C : Collar K ρ H)
include C

lemma height {z w : ℂ} (hz : z ∈ S H) (hw : w ∈ S H) (h : ρ z = ρ w) : w.im = z.im := by
  obtain ⟨n, rfl⟩ := C.inj z hz w hw h; simp

lemma mem_D {t : ℝ} {z : ℂ} (hz : z ∈ S H) (ht : t ≤ H) : ρ z ∈ D K ρ t ↔ z.im < t := by
  constructor
  · rintro (h | ⟨w, hw, h⟩)
    · exact absurd h (C.avoid z hz)
    · rw [← C.height hz (S_mono ht hw) h.symm]; exact hw.2
  · exact fun h => .inr ⟨z, ⟨hz.1, h⟩, rfl⟩

lemma mem_Dc {t : ℝ} {z : ℂ} (hz : z ∈ S H) (ht : t < H) : ρ z ∈ Dc K ρ t ↔ z.im ≤ t := by
  constructor
  · rintro (h | ⟨w, hw, h⟩)
    · exact absurd h (C.avoid z hz)
    · rw [← C.height hz ⟨hw.1, hw.2.trans_lt ht⟩ h.symm]; exact hw.2
  · exact fun h => .inr ⟨z, ⟨hz.1, h⟩, rfl⟩

lemma D_diff {t : ℝ} (ht : t ≤ H) : D K ρ t \ K = ρ '' S t := by
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨h | h, h'⟩; exacts [absurd h h', h]
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨.inr ⟨z, hz, rfl⟩, C.avoid z (S_mono ht hz)⟩

lemma isCompact_Dc {t : ℝ} (ht0 : 0 < t) (ht : t < H) : IsCompact (Dc K ρ t) := by
  classical
  refine isCompact_of_finite_subcover fun {ι} U hU hcov => ?_
  obtain ⟨F₁, hF₁⟩ := C.compact.elim_finite_subcover U hU (subset_union_left.trans hcov)
  obtain ⟨ε, hε, hlow⟩ := C.low _ (isOpen_biUnion fun i (_ : i ∈ F₁) => hU i) hF₁
  have hb := compact_band (a := min (ε / 2) t) (b := t) C.cont C.period (by positivity) ht
  obtain ⟨F₂, hF₂⟩ := hb.elim_finite_subcover U hU (Subset.trans (by
    rintro _ ⟨z, hz, rfl⟩
    exact .inr ⟨z, ⟨lt_of_lt_of_le (by positivity) hz.1, hz.2⟩, rfl⟩) hcov)
  refine ⟨F₁ ∪ F₂, ?_⟩
  rw [Finset.set_biUnion_union]
  rintro p (hp | ⟨z, hz, rfl⟩)
  · exact .inl (hF₁ hp)
  · rcases lt_or_ge z.im ε with h | h
    · exact .inl (hlow z ⟨hz.1, hz.2.trans_lt ht⟩ h)
    · exact .inr (hF₂ ⟨z, ⟨(min_le_left _ _).trans (by linarith), hz.2⟩, rfl⟩)

lemma isConnected_D {t : ℝ} (ht0 : 0 < t) (ht : t ≤ H) : IsConnected (D K ρ t) :=
  by
  refine ⟨C.conn.nonempty.mono subset_union_left, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  have hρ : IsPreconnected (ρ '' S t) :=
    isPreconnected_band C.cont (convex_Ioo 0 t) (Ioo_subset_Ioo_right ht)
  have key :
    ∀ u v : Set ℂ,
      IsOpen u → IsOpen v → D K ρ t ⊆ u ∪ v → D K ρ t ∩ (u ∩ v) = ∅ → K ⊆ u → D K ρ t ⊆ u :=
    by
    intro u v hu hv huv hd hK
    obtain ⟨ε, hε, hlow⟩ := C.low u hu hK
    have hm : 0 < min (ε / 2) (t / 2) := by positivity
    have hz : ((min (ε / 2) (t / 2) : ℝ) * I : ℂ) ∈ S t :=
      by
      constructor
      · simpa using hm
      · simpa using .inr (by linarith)
    have h1 := hlow _ (S_mono ht hz) (by simpa using .inl (by linarith))
    rcases
      isPreconnected_iff_subset_of_disjoint.1 hρ u v hu hv (subset_union_right.trans huv)
        (eq_empty_of_subset (inter_subset_inter_left _ subset_union_right) hd) with
      h | h
    · exact union_subset hK h
    · exact absurd (hd.subset ⟨.inr ⟨_, hz, rfl⟩, h1, h ⟨_, hz, rfl⟩⟩) (notMem_empty _)
  intro u v hu hv huv hd
  rcases
    isPreconnected_iff_subset_of_disjoint.1 C.conn.isPreconnected u v hu hv
      (subset_union_left.trans huv)
      (eq_empty_of_subset (inter_subset_inter_left _ subset_union_left) hd) with
    h | h
  · exact .inl (key u v hu hv huv hd h)
  · exact .inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

lemma isPreconnected_compl {t : ℝ} (ht0 : 0 < t) (ht : t < H) : IsPreconnected (D K ρ t)ᶜ :=
  by
  have hDo : IsOpen (D K ρ t) := C.nhd t ht0 ht
  have hlv : lvl ρ t ⊆ (D K ρ t)ᶜ :=
    by
    rintro _ ⟨z, hz, rfl⟩ h
    have hz' : z.im = t := hz
    rw [C.mem_D ⟨by linarith, by linarith⟩ ht.le] at h; linarith
  have hlc : IsPreconnected (lvl ρ t) := isPreconnected_lvl C.cont ⟨ht0, ht⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  have key :
    ∀ u v : Set ℂ,
      IsClosed u →
        IsClosed v →
          (D K ρ t)ᶜ ⊆ u ∪ v → (D K ρ t)ᶜ ∩ (u ∩ v) = ∅ → lvl ρ t ⊆ u → (D K ρ t)ᶜ ⊆ u :=
    by
    intro u v hu hv huv hd hl
    have hB : (D K ρ t)ᶜ ∩ v = (Dc K ρ t)ᶜ ∩ uᶜ :=
      by
      ext q; constructor
      · rintro ⟨h1, h2⟩
        have hqu : q ∉ u := fun h =>
          (show q ∉ (∅ : Set ℂ) from notMem_empty _) (hd ▸ ⟨h1, h, h2⟩)
        refine ⟨?_, hqu⟩
        rintro (h | ⟨z, hz, rfl⟩)
        · exact h1 (.inl h)
        · rcases hz.2.eq_or_lt with h3 | h3
          · exact hqu (hl ⟨z, h3, rfl⟩)
          · exact h1 (.inr ⟨z, ⟨hz.1, h3⟩, rfl⟩)
      · rintro ⟨h1, h2⟩
        have h3 : q ∈ (D K ρ t)ᶜ := fun h => h1 (D_subset_Dc h)
        exact ⟨h3, (huv h3).resolve_left h2⟩
    have hcl : IsClopen ((D K ρ t)ᶜ ∩ v) :=
      ⟨hDo.isClosed_compl.inter hv,
        hB ▸ (C.isCompact_Dc ht0 ht).isClosed.isOpen_compl.inter hu.isOpen_compl⟩
    rcases isClopen_iff.1 hcl with h | h
    · intro q hq
      exact (huv hq).resolve_right fun h1 => notMem_empty q (h ▸ ⟨hq, h1⟩)
    · obtain ⟨a, ha⟩ := C.conn.nonempty
      exact absurd (.inl ha) (h ▸ mem_univ a : a ∈ (D K ρ t)ᶜ ∩ v).1
  intro u v hu hv huv hd
  rcases
    isPreconnected_iff_subset_of_disjoint_closed.1 hlc u v hu hv (hlv.trans huv)
      (eq_empty_of_subset (inter_subset_inter_left _ hlv) hd) with
    h | h
  · exact .inl (key u v hu hv huv hd h)
  · exact .inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

lemma isDisk {t : ℝ} (ht0 : 0 < t) (ht : t < H) : IsDisk (D K ρ t) :=
  ⟨C.nhd t ht0 ht, C.isConnected_D ht0 ht.le, C.isPreconnected_compl ht0 ht⟩

omit C in
/-- The circle of height `y` separates the disk below it from the outside. -/
lemma cover_lvl {y : ℝ} : (lvl ρ y)ᶜ ⊆ D K ρ y ∪ (Dc K ρ y)ᶜ := by
  intro q hq
  by_cases h : q ∈ Dc K ρ y
  · left
    rcases h with h | ⟨z, hz, rfl⟩
    · exact .inl h
    · exact .inr ⟨z, ⟨hz.1, lt_of_le_of_ne hz.2 fun h => hq ⟨z, h, rfl⟩⟩, rfl⟩
  · exact .inr h

/--
The component of a set `P` that contains `K`, when `P` contains the disk and misses its boundary
circle.
-/
lemma component {t : ℝ} (ht0 : 0 < t) (ht : t < H) {P : Set ℂ} (h1 : D K ρ t ⊆ P)
    (h2 : Disjoint P (lvl ρ t)) {x : ℂ} (hx : x ∈ K) : connectedComponentIn P x = D K ρ t :=
  by
  refine
    Subset.antisymm ?_
      ((C.isConnected_D ht0 ht.le).isPreconnected.subset_connectedComponentIn (.inl hx) h1)
  have h3 : connectedComponentIn P x ⊆ D K ρ t ∪ (Dc K ρ t)ᶜ :=
    ((connectedComponentIn_subset P x).trans h2.subset_compl_right).trans cover_lvl
  rcases
    isPreconnected_connectedComponentIn.subset_or_subset (C.nhd t ht0 ht)
      (C.isCompact_Dc ht0 ht).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left D_subset_Dc) h3 with
    h | h
  · exact h
  · exact absurd (.inl hx) (h (mem_connectedComponentIn (h1 (.inl hx))))

lemma emb (hd : DifferentiableOn ℂ ρ (S H)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ H) {A : Set ℂ}
    (hA : ∀ z, a < z.im → z.im < b → ρ z ∈ A) : Emb (fun z => ρ (z + a * I)) (b - a) A :=
  by
  have hm : ∀ z ∈ S (b - a), z + a * I ∈ S H := fun z hz =>
    by
    have h1 := hz.1; have h2 := hz.2
    simp only [S, mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
      mul_zero, add_zero]
    constructor <;> linarith
  refine ⟨hd.comp (by fun_prop) hm, fun z hz => ?_, fun z hz w hw h => ?_, fun z hz => ?_⟩
  · have := C.period _ (hm z hz)
    rw [← this]; congr 1; ring
  · obtain ⟨n, hn⟩ := C.inj _ (hm z hz) _ (hm w hw) h
    exact ⟨n, by linear_combination hn⟩
  · have h1 := hz.1; have h2 := hz.2
    exact hA _ (by simpa using h1) (by simp; linarith)

/--
`mod (V(b) \ L) ≥ b - a` if `L` is contained in the closed disk of height `a` (or in `K`, if `a =
0`).
-/
lemma modGE (hd : DifferentiableOn ℂ ρ (S H)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ H)
    {L : Set ℂ} (hL : L ⊆ Dc K ρ a) : ModGE (D K ρ b) L (b - a) :=
  by
  refine
    ⟨_, C.emb hd ha hb (fun z h1 h2 => ⟨.inr ⟨z, ⟨by linarith, h2⟩, rfl⟩, fun h => ?_⟩),
      fun y hy => ?_⟩
  · have hz : z ∈ S H := ⟨by linarith, by linarith⟩
    exact absurd ((C.mem_Dc hz (by linarith)).1 (hL h)) (not_le.2 h1)
  · have hy1 := hy.1; have hy2 := hy.2
    have e : lvl (fun z => ρ (z + a * I)) y = lvl ρ (y + a) :=
      by
      ext q; constructor
      · rintro ⟨z, hz, rfl⟩
        exact
          ⟨z + a * I, by
            have : z.im = y := hz
            simp [this], rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact
          ⟨z - a * I, by
            have : z.im = y + a := hz
            simp [this], by simp⟩
    rw [e]
    have hya0 : 0 < y + a := by linarith
    have hyaH : y + a < H := by linarith
    have hLD : L ⊆ D K ρ (y + a) := hL.trans (Dc_subset_D (by linarith))
    refine
      sep_of_open (C.nhd _ hya0 hyaH) (C.isCompact_Dc hya0 hyaH).isClosed.isOpen_compl
        (disjoint_compl_right.mono_left D_subset_Dc) cover_lvl hLD
        (compl_subset_compl.2 (Dc_subset_D (by linarith))) ?_
    rw [disjoint_right]
    rintro _ ⟨z, hz, rfl⟩ h
    have hz' : z.im = y + a := hz
    have := (C.mem_D ⟨by linarith, by linarith⟩ hyaH.le).1 (hLD h)
    linarith

/--
Comparison with a round annulus: if the disk of height `t` contains the disk of radius `d` about
`x` and
`K` has radius at most `r` about `x`, then `d ≤ e^{2πt} r`. -/
lemma round (hd : DifferentiableOn ℂ ρ (S H)) {t : ℝ} (ht0 : 0 < t) (ht : t < H) {x : ℂ}
    {r d : ℝ} (hr : 0 < r) (hK : K ⊆ closedBall x r) (hdD : ball x d ⊆ D K ρ t) :
    d ≤ Real.exp (2 * π * t) * r :=
  by
  have hpi := Real.pi_pos
  rcases le_or_gt d r with h | h
  · refine h.trans (le_mul_of_one_le_left hr.le (Real.one_le_exp (by positivity)))
  have hE := C.emb hd (a := 0) (b := t) le_rfl ht.le (A := univ) fun _ _ _ => mem_univ _
  have hE' : Emb ρ t univ := by simpa using hE
  have key :=
    log_le_of_segments ht0 hE'.diff hE'.injOn (x := x) hr h
      (by
        intro q hq u
        have hmem : ∀ y : ℝ, 0 < y → y ≤ t → (u + y * I : ℂ) ∈ S H := fun y h1 h2 => by
          simp only [S, mem_ofPred_eq, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
          exact ⟨h1, by linarith⟩
        obtain ⟨ε, hε, hlow⟩ :=
          C.low (ball x q) isOpen_ball (hK.trans (closedBall_subset_ball hq.1))
        set y₀ := min (ε / 2) t
        have hy₀ : 0 < y₀ := by positivity
        have hy₀t : y₀ ≤ t := min_le_right _ _
        have h1 : ‖ρ (u + y₀ * I) - x‖ ≤ q :=
          by
          have :=
            hlow (u + y₀ * I) (hmem _ hy₀ hy₀t)
              (by
                rw [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
                exact (min_le_left _ _).trans_lt (by linarith))
          rw [mem_ball, dist_eq_norm] at this; exact this.le
        have h2 : q < ‖ρ (u + t * I) - x‖ :=
          by
          refine hq.2.trans_le ?_
          by_contra! h3
          have h4 : ρ (u + t * I) ∈ D K ρ t := hdD (by rwa [mem_ball, dist_eq_norm])
          rw [C.mem_D (hmem t ht0 le_rfl) ht.le] at h4
          simp at h4
        have hc : ContinuousOn (fun y : ℝ => ‖ρ (u + y * I) - x‖) (Icc y₀ t) :=
          ((C.cont.comp (f := fun y : ℝ => (u + y * I : ℂ)) (by fun_prop)
                  fun y (hy : y ∈ Icc y₀ t) => hmem y (hy₀.trans_le hy.1) hy.2).sub
              continuousOn_const).norm
        obtain ⟨y, hy, hyq⟩ := intermediate_value_Icc hy₀t hc ⟨h1, h2.le⟩
        refine ⟨y, ⟨hy₀.trans_le hy.1, lt_of_le_of_ne hy.2 ?_⟩, hyq⟩
        rintro rfl
        simp only at hyq; linarith)
  rwa [Real.log_le_iff_le_exp (div_pos (hr.trans h) hr), div_le_iff₀ hr] at key

end Collar

/-! ## 6.2 Funnels and the pullback of a disk by the return -/

lemma mid_mem {a : ℝ} (ha : 0 < a) : ((a / 2 : ℝ) * I : ℂ) ∈ S a := by
  have : (((a / 2 : ℝ) : ℂ) * I).im = a / 2 := by simp
  exact ⟨by rw [this]; positivity, by rw [this]; linarith⟩

lemma isOpen_image_of_ne {E : ℂ → ℂ} {m : ℝ} (hE : DifferentiableOn ℂ E (S m)) {a b : ℂ}
    (ha : a ∈ S m) (hb : b ∈ S m) (hab : E a ≠ E b) {O : Set ℂ} (hO : IsOpen O)
    (hOm : O ⊆ S m) : IsOpen (E '' O) :=
  by
  have hc : IsPreconnected (S m) :=
    ((convex_Ioo 0 m).linear_preimage Complex.imLm).isPreconnected
  rcases (hE.analyticOnNhd (isOpen_S m)).is_constant_or_isOpen hc with ⟨w, hw⟩ | h
  · exact absurd ((hw a ha).trans (hw b hb).symm) hab
  · exact h O hOm hO

/--
The points whose orbit stays in the domain `U'` of `F` for `j` steps and then lands in `V`: the
set `F⁻ʲ(V)` for the
partial map `F : U' → U`. -/
def pre (F : ℂ → ℂ) (U' : Set ℂ) (j : ℕ) (V : Set ℂ) : Set ℂ :=
  {z | (∀ l < j, F^[l] z ∈ U') ∧ F^[j] z ∈ V}

/--
The degree of the last pullback: `F^(p-i)` maps `K i` onto `K 0` with degree `k = 2` if `i = 0`,
and `k = 1` otherwise.
-/
def deg (i : ℕ) : ℕ :=
  if i = 0 then 2 else 1

lemma deg_pos (i : ℕ) : 0 < deg i := by unfold deg; split_ifs <;> norm_num

/-- The setting of Section 6.2: a map `F : U' → U` with a cycle `K 0, …, K (p-1)` (`K p = K 0`),
and the annular covers of
`S = U \ ⋃ K i` at the ends `K i`, written as maps `P i` on the strips `S (h i)`.

ALL FIELDS ARE PROVED where used (`CoverFacts.funnels_of`): they are the definition of a cycle of
continua, and textbook facts on hyperbolic surfaces for the
annular covers. The number `h i` is the modulus of the cover (`1/h i` is the local width).
* `holo`, `period`, `maps`, `cover`: `P i` is a holomorphic covering map from the cylinder `A_(h
  i)` to `S` (`cover` is not
  used in the proofs; it is there so that `h i` is the height of the paper and Lemma 6.3 can be
  stated for it);
* `collar`: the lower half of the cylinder (the funnel) embeds as a collar of `K i`;
* `disj`: distinct funnels are disjoint. -/
structure Funnels (F : ℂ → ℂ) (U' U : Set ℂ) (p : ℕ) (K : ℕ → Set ℂ) (h : ℕ → ℝ) (P : ℕ → ℂ → ℂ)
    : Prop where
  p_pos : 0 < p
  cont : ContinuousOn F U'
  sub : U' ⊆ U
  dom : ∀ i < p, K i ⊆ U'
  step : ∀ i < p, F '' K i = K (i + 1)
  cyc : K p = K 0
  h_pos : ∀ i < p, 0 < h i
  holo : ∀ i < p, DifferentiableOn ℂ (P i) (S (h i))
  period : ∀ i < p, ∀ z ∈ S (h i), P i (z + 1) = P i z
  maps : ∀ i < p, MapsTo (P i) (S (h i)) (U \ ⋃ j ∈ Iio p, K j)
  cover : ∀ i (hi : i < p), IsCoveringMap (maps i hi).restrict
  collar : ∀ i < p, Collar (K i) (P i) (h i / 2)
  disj : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (D (K i) (P i) (h i / 2)) (D (K j) (P j) (h j / 2))

/--
The pullbacks `F^(p-i)`, from `K i` to `K 0`. The annular cover of `F^-(p-i)(U) \ F^-(p-i)(⋃ K)`
at `K i` is the cylinder
`A_(h 0 / k)`, `k = deg i`, for the structure pulled back by `F^(p-i)`; it is `A_(m i)` for the
usual structure, and the
identity is the quasiconformal map `χ i`. The inclusion in `S` lifts to `J i`. So `P i ∘ J i ∘ χ
i` is the covering map,
and `F^(p-i)` lifts to `z ↦ k z`.

ACCEPTED (textbook covering theory, as used in the proof of Lemma 6.4): all fields. `hol`, `inj`,
`onto` say
that `J i` is a map as in Section 6.1. That only the last pullback has degree two is part of the
hypothesis that `K` is a
primitive cycle; it enters through `deg`. -/
structure Pull (Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop) (F : ℂ → ℂ) (U' : Set ℂ) (p : ℕ) (h : ℕ → ℝ)
    (P : ℕ → ℂ → ℂ) (κ : ℝ) (χ J : ℕ → ℂ → ℂ) (m : ℕ → ℝ) : Prop where
  qc : ∀ i < p, Q κ (h 0 / deg i) (m i) (χ i)
  hol : ∀ i < p, Hol (J i) (m i) (h i)
  inj :
    ∀ i < p,
      ∃ ε > 0, ∀ z ∈ S (m i), ∀ w ∈ S (m i), z.im < ε → w.im < ε → J i z = J i w → z = w
  onto :
    ∀ i < p, ∀ t > 0, ∃ d > 0, ∀ w ∈ S (h i), w.im < d → ∃ z ∈ S (m i), z.im < t ∧ J i z = w
  orbit : ∀ i < p, ∀ z ∈ S (h 0 / deg i), ∀ l < p - i, F^[l] (P i (J i (χ i z))) ∈ U'
  cov : ∀ i < p, ∀ z ∈ S (h 0 / deg i), F^[p - i] (P i (J i (χ i z))) = P 0 (deg i * z)

section
variable {Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop} {F : ℂ → ℂ} {U' U : Set ℂ} {p : ℕ} {K : ℕ → Set ℂ}
  {h : ℕ → ℝ} {P : ℕ → ℂ → ℂ} {κ : ℝ} {χ J : ℕ → ℂ → ℂ} {m : ℕ → ℝ}

lemma Funnels.iter (A : Funnels F U' U p K h P) {i : ℕ} : ∀ j, i + j ≤ p → F^[j] '' K i = K (i + j)
  | 0, _ => by simp
  | j + 1, hj => by
    rw [Function.iterate_succ', image_comp, A.iter j (by omega), A.step _ (by omega)]; rfl

lemma Funnels.contOn (A : Funnels F U' U p K h P) :
    ∀ j, ContinuousOn F^[j] {z | ∀ l < j, F^[l] z ∈ U'}
  | 0 => by rw [Function.iterate_zero]; exact continuousOn_id
  | j + 1 => by
    rw [Function.iterate_succ']
    exact
      A.cont.comp ((A.contOn j).mono fun z hz l hl => hz l (by omega)) fun z hz =>
        hz j (by omega)

/-- The covering map of the pulled back surface. -/
def cv (P J χ : ℕ → ℂ → ℂ) (i : ℕ) : ℂ → ℂ := fun z => P i (J i (χ i z))

/-- The pulled back collar of `K i`: the cylinder below height `h 0 / (2k)`. This is the paragraph
on the sets `W_t` in
the proof of Lemma 6.4. -/
theorem pulled_collar (hQ : QCFacts Q) (A : Funnels F U' U p K h P) (B : Pull Q F U' p h P κ χ J
    m) {i : ℕ} (hi : i < p) :
    Collar (K i) (cv P J χ i) (h 0 / 2 / deg i) := by
  have hk : (0 : ℝ) < deg i := by exact_mod_cast deg_pos i
  have h0 := A.h_pos 0 A.p_pos
  have hhi := A.h_pos i hi
  set H := h 0 / 2 / deg i
  have hH : 0 < H := by positivity
  have hHle : H ≤ h 0 / deg i := by simp only [H]; gcongr; linarith
  have hsub : S H ⊆ S (h 0 / deg i) := S_mono hHle
  have X := hQ.homeo _ _ _ _ (B.qc i hi)
  have Y := B.hol i hi
  have C := A.collar i hi
  have C0 := A.collar 0 A.p_pos
  have hχ : ∀ z ∈ S H, χ i z ∈ S (m i) := fun z hz => X.maps (hsub hz)
  have hJ : ∀ z ∈ S H, J i (χ i z) ∈ S (h i) := fun z hz => Y.maps _ (hχ z hz)
  have hmul : ∀ z ∈ S H, (deg i * z : ℂ) ∈ S (h 0 / 2) := fun z hz => by
    have h1 := hz.1; have h2 := hz.2
    simp only [H] at h2
    rw [lt_div_iff₀ hk] at h2
    have h3 : ((deg i : ℂ) * z).im = deg i * z.im := by simp
    exact ⟨by rw [h3]; positivity, by rw [h3]; linarith⟩
  have hcov : ∀ z ∈ S H, F^[p - i] (cv P J χ i z) = P 0 (deg i * z) := fun z hz => B.cov i hi z
      (hsub hz)
  have hcont : ContinuousOn (cv P J χ i) (S H) :=
    (A.holo i hi).continuousOn.comp (Y.diff.continuousOn.comp (X.cont.mono hsub) hχ) hJ
  have hper : ∀ z ∈ S H, cv P J χ i (z + 1) = cv P J χ i z := fun z hz => by
    simp only [cv]; rw [X.period z (hsub hz), Y.period _ (hχ z hz), A.period i hi _ (hJ z hz)]
  -- low points stay low
  have hlowJ : ∀ η > 0, ∃ ε > 0, ∀ z ∈ S H, z.im < ε → (J i (χ i z)).im < η := by
    intro η hη
    obtain ⟨d, hd, h1⟩ := Y.lower (η / 2) (by positivity)
    obtain ⟨d', hd', h2⟩ := X.lower (d / 2) (by positivity)
    exact ⟨d', hd', fun z hz hz' => (h1 _ (hχ z hz) ((h2 z (hsub hz) hz').trans_lt (by
        linarith))).trans_lt (by linarith)⟩
  have hopn : ∀ O ⊆ S H, IsOpen O → IsOpen (cv P J χ i '' O) := by
    intro O hOH hO
    have e : cv P J χ i '' O = P i '' (J i '' (χ i '' O)) := by simp only [image_image]; rfl
    have h1 := X.isOpen_image hO (hOH.trans hsub)
    have hm0 : 0 < m i := by
      have := X.maps (hsub (mid_mem hH))
      exact this.1.trans this.2
    have hz := mid_mem hm0
    have h2 : IsOpen (J i '' (χ i '' O)) := by
      refine isOpen_image_of_ne Y.diff hz (b := (m i / 2 : ℝ) * I + 1) (by simpa [S] using hz)
          ?_ h1 ?_
      · rw [Y.period _ hz]; simp
      · rintro _ ⟨z, hz, rfl⟩; exact hχ z (hOH hz)
    rw [e]
    have hw : ((h i / 4 : ℝ) * I : ℂ) ∈ S (h i / 2) := by
      simp [S]; constructor <;> linarith
    have hw' : ((h i / 4 : ℝ) * I + (1 / 2 : ℝ) : ℂ) ∈ S (h i / 2) := by simpa [S] using hw
    refine isOpen_image_of_ne (A.holo i hi) (S_mono (by linarith) hw) (S_mono (by linarith) hw')
        (fun heq => ?_) h2 ?_
    · obtain ⟨n, hn⟩ := C.inj _ hw _ hw' heq
      have h3 := congrArg Complex.re hn
      simp only [add_re, mul_I_re, ofReal_im, neg_zero, intCast_re, ofReal_re] at h3
      have h4 : (1 : ℝ) = 2 * n := by linarith
      have h5 : (1 : ℤ) = 2 * n := by exact_mod_cast h4
      omega
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hJ z (hOH hz)
  -- the covering has degree exactly `k`
  have hhalf : i = 0 → ∀ z ∈ S H, cv P J χ i z ≠ cv P J χ i (z + (1 / 2 : ℝ)) := by
    intro hi0
    have hdeg : (deg i : ℂ) = 2 := by simp [deg, hi0]
    have hsh : ∀ z ∈ S H, z + ((1 / 2 : ℝ) : ℂ) ∈ S H := fun z hz => by simpa [S] using hz
    have hc2 : ContinuousOn (fun z => cv P J χ i (z + (1 / 2 : ℝ))) (S H) := hcont.comp (by
        fun_prop) hsh
    have hne : IsOpen {z | z ∈ S H ∧ cv P J χ i z ≠ cv P J χ i (z + (1 / 2 : ℝ))} := by
      have := (hcont.sub hc2).isOpen_inter_preimage (isOpen_S H) (isOpen_compl_singleton (x :=
          (0 : ℂ)))
      convert this using 1
      ext z; simp [sub_eq_zero]
    have heq : IsOpen {z | z ∈ S H ∧ cv P J χ i z = cv P J χ i (z + (1 / 2 : ℝ))} := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hz, hzz⟩
      have ho : IsOpen (ball (z + ((1 / 2 : ℝ) : ℂ)) (1 / 8) ∩ S H) := isOpen_ball.inter (isOpen_S
          H)
      have h1 := (hopn _ inter_subset_right ho).mem_nhds ⟨_, ⟨mem_ball_self (by norm_num),
          hsh z hz⟩, hzz.symm⟩
      filter_upwards [(hcont.continuousAt ((isOpen_S H).mem_nhds hz)).preimage_mem_nhds h1,
          (isOpen_S H).mem_nhds hz,
        ball_mem_nhds z (show (0 : ℝ) < 1 / 8 by norm_num)] with u hu huS hub
      refine ⟨huS, ?_⟩
      obtain ⟨w, ⟨hwb, hwS⟩, hwu⟩ := hu
      have h2 : P 0 (deg i * u) = P 0 (deg i * w) := by rw [← hcov u huS, ← hcov w hwS, hwu]
      obtain ⟨n, hn⟩ := C0.inj _ (hmul u huS) _ (hmul w hwS) h2
      rw [hdeg] at hn
      have h3 : w = u + (n / 2 : ℝ) := by push_cast; linear_combination hn / 2
      have h4 : |w.re - u.re - 1 / 2| < 1 / 4 := by
        rw [mem_ball, dist_eq_norm] at hwb hub
        have h5 := (abs_re_le_norm _).trans_lt hwb
        have h6 := (abs_re_le_norm _).trans_lt hub
        simp only [sub_re, add_re, ofReal_re] at h5 h6
        rw [abs_lt] at h5 h6 ⊢
        constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
      rw [h3] at h4
      simp only [add_re, ofReal_re, add_sub_cancel_left, abs_lt] at h4
      have h5 : (0 : ℝ) < n := by linarith [h4.1]
      have h6 : (n : ℝ) < 2 := by linarith [h4.2]
      have h7 : 0 < n := by exact_mod_cast h5
      have h8 : n < 2 := by exact_mod_cast h6
      obtain rfl : n = 1 := by omega
      rw [← hwu, h3]; norm_num
    have hconn : IsPreconnected (S H) := ((convex_Ioo 0 H).linear_preimage
        Complex.imLm).isPreconnected
    -- near the lower end the two values differ
    obtain ⟨ε₁, hε₁, hinj⟩ := B.inj i hi
    obtain ⟨ε₂, hε₂, h2⟩ := hlowJ (h i / 2) (by positivity)
    obtain ⟨ε₃, hε₃, h3⟩ := X.lower (ε₁ / 2) (by positivity)
    set y := min (H / 2) (min (ε₂ / 2) (ε₃ / 2))
    have hy : 0 < y := by positivity
    have hy1 : y ≤ H / 2 := min_le_left _ _
    have hy2 : y ≤ ε₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hy3 : y ≤ ε₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hyS : (y * I : ℂ) ∈ S H := by
      simp only [S, mem_ofPred_eq, mul_I_im, ofReal_re]
      exact ⟨hy, by linarith⟩
    have hyim : ((y : ℂ) * I).im = y := by simp
    have hyim' : ((y : ℂ) * I + ((1 / 2 : ℝ) : ℂ)).im = y := by simp
    have hstart : (y * I : ℂ) ∈ {z | z ∈ S H ∧ cv P J χ i z ≠ cv P J χ i (z + (1 / 2 : ℝ))} := by
      refine ⟨hyS, fun heq => ?_⟩
      have a1 : J i (χ i (y * I)) ∈ S (h i / 2) := ⟨(hJ _ hyS).1, h2 _ hyS (by rw [hyim]; linarith)⟩
      have a2 : J i (χ i (y * I + ((1 / 2 : ℝ) : ℂ))) ∈ S (h i / 2) :=
        ⟨(hJ _ (hsh _ hyS)).1, h2 _ (hsh _ hyS) (by rw [hyim']; linarith)⟩
      obtain ⟨n, hn⟩ := C.inj _ a1 _ a2 heq
      have a3 := per_int Y.period (hχ _ hyS) n
      have a4 := per_int X.period (hsub hyS) n
      rw [mul_one] at a3 a4
      rw [← a3, ← a4] at hn
      have a5 := hinj _ (hχ _ (hsh _ hyS)) _ (hχ _ (add_int_mem hyS n))
        ((h3 _ (hsub (hsh _ hyS)) (by rw [hyim']; linarith)).trans_lt (by linarith))
        ((h3 _ (hsub (add_int_mem hyS n)) (by simp; linarith)).trans_lt (by linarith)) hn
      have a6 := X.injOn (hsub (hsh _ hyS)) (hsub (add_int_mem hyS n)) a5
      have a7 := congrArg Complex.re a6
      simp only [add_re, ofReal_re, intCast_re] at a7
      have a8 : (1 : ℝ) = 2 * n := by linarith
      have a9 : (1 : ℤ) = 2 * n := by exact_mod_cast a8
      omega
    rcases hconn.subset_or_subset hne heq (disjoint_left.2 fun z h1 h2 => h1.2 h2.2)
      (fun z hz => by
        by_cases h1 : cv P J χ i z = cv P J χ i (z + (1 / 2 : ℝ))
        · exact .inr ⟨hz, h1⟩
        · exact .inl ⟨hz, h1⟩) with h1 | h1
    · exact fun z hz => (h1 hz).2
    · exact absurd (h1 hyS).2 hstart.2
  have himg : F^[p - i] '' K i = K 0 := by rw [A.iter _ (by omega), show i + (p - i) = p by omega,
      A.cyc]
  refine ⟨C.compact, C.conn, hcont, hopn, hper, fun z hz w hw hzw => ?_, fun z hz hzK => ?_,
      fun t ht0 htH => ?_,
    fun O hO hKO => ?_⟩
  · have h1 : P 0 (deg i * z) = P 0 (deg i * w) := by rw [← hcov z hz, ← hcov w hw, hzw]
    obtain ⟨n, hn⟩ := C0.inj _ (hmul z hz) _ (hmul w hw) h1
    by_cases hi0 : i = 0
    · have hdeg : (deg i : ℂ) = 2 := by simp [deg, hi0]
      rw [hdeg] at hn
      rcases Int.even_or_odd' n with ⟨l, rfl | rfl⟩
      · exact ⟨l, by push_cast at hn; linear_combination hn / 2⟩
      · exfalso
        have h2 : w = z + (1 / 2 : ℝ) + l := by push_cast at hn ⊢; linear_combination hn / 2
        have h3 : z + ((1 / 2 : ℝ) : ℂ) ∈ S H := by simpa [S] using hz
        exact hhalf hi0 z hz (by rw [hzw, h2, per_eq hper h3])
    · have hdeg : (deg i : ℂ) = 1 := by simp [deg, hi0]
      rw [hdeg] at hn
      exact ⟨n, by linear_combination hn⟩
  · refine C0.avoid _ (hmul z hz) ?_
    rw [← hcov z hz, ← himg]; exact ⟨_, hzK, rfl⟩
  · -- the lower end of the pulled back cylinder covers a neighborhood of `K i`
    obtain ⟨d, hd, h1⟩ := X.lower' t ht0
    obtain ⟨d', hd', h2⟩ := B.onto i hi d hd
    set y := min (d' / 2) (h i / 4)
    have hy : 0 < y := by positivity
    have h3 := C.nhd y hy ((min_le_right _ _).trans_lt (by linarith))
    have h4 : K i ∪ cv P J χ i '' S t = (K i ∪ P i '' S y) ∪ cv P J χ i '' S t := by
      refine Subset.antisymm (union_subset_union_left _ subset_union_left)
        (union_subset (union_subset_union_right _ ?_) subset_union_right)
      rintro _ ⟨w, hw, rfl⟩
      have hw1 := hw.2.trans_le (min_le_left _ _)
      have hw2 := hw.2.trans_le (min_le_right _ _)
      obtain ⟨u, hu, hut, rfl⟩ := h2 w ⟨hw.1, by linarith⟩ (by linarith)
      obtain ⟨z, hz, hzt, rfl⟩ := h1 u hu hut
      exact ⟨z, ⟨hz.1, hzt⟩, rfl⟩
    rw [h4]
    exact h3.union (hopn _ (S_mono htH.le) (isOpen_S t))
  · obtain ⟨ε, hε, h1⟩ := C.low O hO hKO
    obtain ⟨ε', hε', h2⟩ := hlowJ (min ε (h i / 2)) (by positivity)
    exact ⟨ε', hε', fun z hz hz' => h1 _ ⟨(hJ z hz).1, (h2 z hz hz').trans_le (min_le_right _ _)⟩
      ((h2 z hz hz').trans_le (min_le_left _ _))⟩

/--
The component of `F^-(p-i)(V)` that contains `K i`, for `V = V_0(s)`, is `K i` with the part of
the pulled back
cylinder below height `s/k`. -/
theorem component_eq (hQ : QCFacts Q) (A : Funnels F U' U p K h P)
    (B : Pull Q F U' p h P κ χ J m) {i : ℕ} (hi : i < p) {s : ℝ} (hs0 : 0 < s)
    (hs : s < h 0 / 2) {x : ℂ} (hx : x ∈ K i) :
    connectedComponentIn (pre F U' (p - i) (D (K 0) (P 0) s)) x =
      D (K i) (cv P J χ i) (s / deg i) :=
  by
  have hk : (0 : ℝ) < deg i := by exact_mod_cast deg_pos i
  have C := pulled_collar hQ A B hi
  have C0 := A.collar 0 A.p_pos
  have h0 := A.h_pos 0 A.p_pos
  have hsk : s / deg i < h 0 / 2 / deg i := by gcongr
  have hle : h 0 / 2 / deg i ≤ h 0 / deg i := by gcongr; linarith
  have hmul :
    ∀ z : ℂ,
      0 < z.im →
        z.im ≤ s / deg i →
          (deg i * z : ℂ) ∈ S (h 0 / 2) ∧ ((deg i : ℂ) * z).im = deg i * z.im :=
    fun z h1 h2 => by
    rw [le_div_iff₀ hk] at h2
    have h3 : ((deg i : ℂ) * z).im = deg i * z.im := by simp
    exact ⟨⟨by rw [h3]; positivity, by rw [h3]; linarith⟩, h3⟩
  refine C.component (by positivity) hsk ?_ ?_ hx
  · rintro z (hz | ⟨z, hz, rfl⟩)
    · refine ⟨fun l hl => A.dom (i + l) (by omega) ?_, .inl ?_⟩
      · rw [← A.iter l (by omega)]; exact ⟨z, hz, rfl⟩
      · rw [← A.cyc, show p = i + (p - i) by omega, ← A.iter _ (by omega)]
        exact ⟨z, hz, by congr 2; omega⟩
    · have hzS : z ∈ S (h 0 / deg i) := ⟨hz.1, hz.2.trans (hsk.trans_le hle)⟩
      refine ⟨B.orbit i hi z hzS, ?_⟩
      obtain ⟨h1, h2⟩ := hmul z hz.1 hz.2.le
      have h3 : F^[p - i] (cv P J χ i z) = _ := B.cov i hi z hzS
      rw [h3, C0.mem_D h1 hs.le, h2]
      have := hz.2; rw [lt_div_iff₀ hk] at this; linarith
  · rw [disjoint_right]
    rintro _ ⟨z, hz, rfl⟩ hmem
    have hz' : z.im = s / deg i := hz
    have hz0 : 0 < z.im := by rw [hz']; positivity
    obtain ⟨h1, h2⟩ := hmul z hz0 hz'.le
    have h3 : F^[p - i] (cv P J χ i z) = _ :=
      B.cov i hi z ⟨hz0, by rw [hz']; exact hsk.trans_le hle⟩
    have h4 := hmem.2
    rw [h3, C0.mem_D h1 hs.le, h2, hz', mul_div_cancel₀ _ hk.ne'] at h4
    exact lt_irrefl _ h4

end

/--
`g : V' → V` is proper of degree two: preimages of compact sets are compact, `g` is onto, and
every point of `V` outside
the continuum `K₀`, which contains the critical value, has exactly two preimages. -/
structure ProperTwo (g : ℂ → ℂ) (V' V K₀ : Set ℂ) : Prop where
  cont : ContinuousOn g V'
  image : g '' V' = V
  proper : ∀ C ⊆ V, IsCompact C → IsCompact (V' ∩ g ⁻¹' C)
  two : ∀ w ∈ V \ K₀, (V' ∩ g ⁻¹' { w }).ncard = 2

/-- The conclusions of Lemma 6.4 on `V = V_0(s)` and `V'`. -/
structure Restriction (F : ℂ → ℂ) (p : ℕ) (K : ℕ → Set ℂ) (h : ℕ → ℝ) (P : ℕ → ℂ → ℂ)
    (κ ν s δ : ℝ) (V V' : Set ℂ) : Prop where
  disk : IsDisk V
  disk' : IsDisk V'
  inside : closure V' ⊆ D (K 0) (P 0) (s - δ / 2)
  compact : IsCompact (closure V')
  sub : closure V' ⊆ V
  mod_ge : ModGE V (closure V') (δ / 2)
  proper : ProperTwo F^[p] V' V (K 0)
  core : K 0 ⊆ V'
  mod_core : ∃ m', s / (2 * κ) ≤ m' ∧ IsMod (V' \ K 0) m'
  images : ∀ i, 1 ≤ i → i < p → F^[i] '' V' ⊆ D (K i) (P i) (ν / 3)
  disj : ∀ i, 1 ≤ i → i < p → Disjoint (D (K i) (P i) (ν / 3)) V
  disj' :
    ∀ i j,
      1 ≤ i →
        i < p →
          1 ≤ j → j < p → i ≠ j → Disjoint (D (K i) (P i) (ν / 3)) (D (K j) (P j) (ν / 3))

private lemma pulled_collar_modulus {Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop} {F : ℂ → ℂ}
    {U' U : Set ℂ} {p : ℕ} {K : ℕ → Set ℂ} {h : ℕ → ℝ} {P χ J : ℕ → ℂ → ℂ}
    {κ s : ℝ} {m : ℕ → ℝ} (hQ : QCFacts Q) (A : Funnels F U' U p K h P)
    (B : Pull Q F U' p h P κ χ J m) (h1 : 1 ≤ κ) (hs20 : 0 < s / 2)
    (hs2 : s / 2 < h 0 / 2 / 2) (C : Collar (K 0) (cv P J χ 0) (h 0 / 2 / 2)) :
    ∃ m', s / (2 * κ) ≤ m' ∧ IsMod (D (K 0) (cv P J χ 0) (s / 2) \ K 0) m' := by
  have hq0 := B.qc 0 A.p_pos
  have hdeg : ((deg 0 : ℕ) : ℝ) = 2 := by simp [deg]
  rw [hdeg] at hq0
  obtain ⟨m', e, hm', he1, he2, he3, he4, -⟩ := hQ.sub κ _ _ _ (s / 2) h1 hq0 hs20 (by linarith)
  have X := hQ.homeo _ _ _ _ hq0
  have Y := B.hol 0 A.p_pos
  have hκ0 : 0 < κ := by linarith
  have hm0 : 0 < m' := lt_of_lt_of_le (by positivity) hm'
  refine ⟨m', by rw [show s / (2 * κ) = s / 2 / κ by field_simp]; exact hm',
    hm0, fun z => P 0 (J 0 (e z)), ?_, ?_⟩
  · have hemaps : ∀ z ∈ S m', ∃ u ∈ S (s / 2), χ 0 u = e z := fun z hz => he4.subset ⟨z, hz, rfl⟩
    have hsS : S (s / 2) ⊆ S (h 0 / 2) := S_mono (by linarith)
    have hem : MapsTo e (S m') (S (m 0)) := fun z hz => by
      obtain ⟨u, hu, hue⟩ := hemaps z hz
      rw [← hue]; exact X.maps (hsS hu)
    refine ⟨(A.holo 0 A.p_pos).comp (Y.diff.comp he1 hem) fun z hz => Y.maps _ (hem hz),
      fun z hz => ?_,
      fun z hz w hw hzw => ?_, fun z hz => ?_⟩
    · rw [he3 z hz, Y.period _ (hem hz), A.period 0 A.p_pos _ (Y.maps _ (hem hz))]
    · obtain ⟨u, hu, hue⟩ := hemaps z hz
      obtain ⟨v, hv, hve⟩ := hemaps w hw
      rw [← hue, ← hve] at hzw
      obtain ⟨n, rfl⟩ := C.inj u (S_mono hs2.le hu) v (S_mono hs2.le hv) hzw
      refine ⟨n, he2 hw (add_int_mem hz n) ?_⟩
      have a1 := per_int X.period (hsS hu) n
      have a2 := per_int he3 hz n
      rw [a2, ← hve, a1, hue]
    · obtain ⟨u, hu, hue⟩ := hemaps z hz
      rw [C.D_diff hs2.le]
      exact ⟨u, hu, by simp only [cv]; rw [hue]⟩
  · rw [C.D_diff hs2.le]
    have a1 : (fun z => P 0 (J 0 (e z))) '' S m' =
        (fun z => P 0 (J 0 z)) '' (e '' S m') := by rw [image_image]
    rw [a1, he4, image_image]; rfl

private lemma funnel_height_le {ν : ℝ} (hν : 0 < ν) :
    ν / 8 * Real.exp (-(16 / (3 * ν))) ≤ ν / 8 := by
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity)))

/-- **Lemma 6.4.** For every `ν > 0` there are `s ∈ (0, ν/4)`, `δ > 0` and `κ_ν > 1` such that for
every `F` of dilatation at most `κ_ν` with all heights at least `ν`, the component `V'` of
`F^{-p}(V_0(s))` that contains `K 0` has the properties in `Restriction`. -/
theorem lemma_6_4 {Q} (hQ : QCFacts Q) {ν : ℝ} (hν : 0 < ν) :
    ∃ s ∈ Ioo 0 (ν / 4), ∃ δ > 0, δ < s ∧ ∃ κν > 1,
    ∀ F U' U p K h P κ χ J m, Funnels F U' U p K h P → Pull Q F U' p h P κ χ J m → 1 ≤ κ → κ ≤ κν →
      (∀ i < p, ν ≤ h i) → ∀ x ∈ K 0, Restriction F p K h P κ ν s δ (D (K 0) (P 0) s)
        (connectedComponentIn (pre F U' p (D (K 0) (P 0) s)) x) := by
  set s := ν / 8 * Real.exp (-(16 / (3 * ν)))
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ ν / 8 := funnel_height_le hν
  obtain ⟨κ₁, hκ₁, ha⟩ := lemma_6_2_a hQ hν hs0 le_rfl
  obtain ⟨κ₂, hκ₂, hb⟩ := lemma_6_2_b hQ (ν := ν) hs0 (by linarith)
  have hg0 := gain_pos hs0
  have hg1 := gain_lt hs0
  refine ⟨s, ⟨hs0, by linarith⟩, gain s, hg0, hg1, min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro F U' U p K h P κ χ J m A B h1 h2 hh x hx
  have h0 := hh 0 A.p_pos
  have hsh : s < h 0 / 2 := by linarith
  have C0 := A.collar 0 A.p_pos
  have C := pulled_collar hQ A B A.p_pos
  have hd0 : DifferentiableOn ℂ (P 0) (S (h 0 / 2)) :=
    (A.holo 0 A.p_pos).mono (S_mono (by linarith))
  have hdeg : ((deg 0 : ℕ) : ℝ) = 2 := by simp [deg]
  have hdegc : ((deg 0 : ℕ) : ℂ) = 2 := by simp [deg]
  have hV' := component_eq hQ A B A.p_pos hs0 hsh hx
  rw [Nat.sub_zero, hdeg] at hV'
  rw [hV']
  rw [hdeg] at C
  have hs2 : s / 2 < h 0 / 2 / 2 := by linarith
  have hs20 : 0 < s / 2 := by positivity
  have hq0 := B.qc 0 A.p_pos
  rw [hdeg] at hq0
  have hcov : ∀ z ∈ S (h 0 / 2), F^[p] (cv P J χ 0 z) = P 0 (2 * z) := fun z hz => by
    have := B.cov 0 A.p_pos z (by rw [hdeg]; exact hz)
    rw [hdegc] at this; exact this
  have hmul : ∀ z ∈ S (h 0 / 2 / 2), (2 * z : ℂ) ∈ S (h 0 / 2) ∧
      (2 * z : ℂ).im = 2 * z.im := fun z hz => by
    have h3 : (2 * z : ℂ).im = 2 * z.im := by simp
    exact ⟨⟨by rw [h3]; linarith [hz.1], by rw [h3]; linarith [hz.2]⟩, h3⟩
  have hhalfS : S (h 0 / 2 / 2) ⊆ S (h 0 / 2) := S_mono (by linarith)
  -- heights of the pulled back disk
  have hheight : ∀ z : ℂ, 0 < z.im → z.im ≤ s / 2 → (J 0 (χ 0 z)).im ≤ s - gain s :=
    hb κ (h 0) (m 0) (χ 0) (J 0) h1 (h2.trans (min_le_right _ _)) h0 hq0 (B.hol 0 A.p_pos)
  have hJ0 : ∀ z : ℂ, 0 < z.im → z.im ≤ s / 2 → 0 < (J 0 (χ 0 z)).im := fun z hz hz' =>
    ((B.hol 0 A.p_pos).maps _ ((hQ.homeo _ _ _ _ hq0).maps ⟨hz, by linarith⟩)).1
  have hDc : Dc (K 0) (cv P J χ 0) (s / 2) ⊆ Dc (K 0) (P 0) (s - gain s) := by
    rintro q (hq | ⟨z, hz, rfl⟩)
    · exact .inl hq
    · exact .inr ⟨_, ⟨hJ0 z hz.1 hz.2, hheight z hz.1 hz.2⟩, rfl⟩
  have hcomp := C.isCompact_Dc hs20 hs2
  have hcl : closure (D (K 0) (cv P J χ 0) (s / 2)) ⊆ Dc (K 0) (cv P J χ 0) (s / 2) :=
    closure_minimal D_subset_Dc hcomp.isClosed
  have hins := (hcl.trans hDc).trans (Dc_subset_D (show s - gain s < s - gain s / 2 by linarith))
  have himgK : F^[p] '' K 0 = K 0 := by rw [A.iter p (by omega), zero_add, A.cyc]
  -- the orbit of the closed pulled back disk
  have horb : ∀ q ∈ Dc (K 0) (cv P J χ 0) (s / 2), ∀ l < p, F^[l] q ∈ U' := by
    rintro q (hq | ⟨z, hz, rfl⟩) l hl
    · refine A.dom l hl ?_
      have := A.iter (i := 0) l (by omega)
      rw [zero_add] at this; rw [← this]; exact ⟨q, hq, rfl⟩
    · exact B.orbit 0 A.p_pos z ⟨hz.1, by rw [hdeg]; linarith [hz.2]⟩ l (by simpa using hl)
  have hcontF : ContinuousOn F^[p] (Dc (K 0) (cv P J χ 0) (s / 2)) := (A.contOn p).mono horb
  have hmemD : ∀ z : ℂ, z ∈ S (s / 2) →
      F^[p] (cv P J χ 0 z) = P 0 (2 * z) ∧ (2 * z : ℂ) ∈ S (h 0 / 2) ∧
      (2 * z : ℂ).im = 2 * z.im := fun z hz => by
    have hz' := S_mono hs2.le hz
    exact ⟨hcov z (hhalfS hz'), (hmul z hz').1, (hmul z hz').2⟩
  refine ⟨C0.isDisk hs0 hsh, C.isDisk hs20 hs2, hins, hcomp.of_isClosed_subset isClosed_closure hcl,
    hins.trans (D_mono (by linarith)), ?_, ⟨hcontF.mono D_subset_Dc, ?_, ?_, ?_⟩,
    subset_union_left, ?_, ?_, ?_, ?_⟩
  · have := C0.modGE hd0 (a := s - gain s / 2) (b := s)
      (by linarith) hsh.le (hins.trans D_subset_Dc)
    simpa using this
  · -- onto
    apply Subset.antisymm
    · rintro _ ⟨q, hq | ⟨z, hz, rfl⟩, rfl⟩
      · exact .inl (himgK ▸ ⟨q, hq, rfl⟩)
      · obtain ⟨e1, e2, e3⟩ := hmemD z hz
        rw [e1, C0.mem_D e2 hsh.le, e3]; linarith [hz.2]
    · rintro q (hq | ⟨z, hz, rfl⟩)
      · obtain ⟨q', hq', rfl⟩ := himgK.symm.subset hq
        exact ⟨q', .inl hq', rfl⟩
      · have hz2 : z / 2 ∈ S (s / 2) := by
          have e : (z / 2).im = z.im / 2 := by simp
          exact ⟨by rw [e]; linarith [hz.1], by rw [e]; linarith [hz.2]⟩
        refine ⟨_, .inr ⟨z / 2, hz2, rfl⟩, ?_⟩
        rw [(hmemD _ hz2).1]; congr 1; ring
  · -- proper
    intro E hEV hE
    have : Nonempty (Ioo 0 s) := ⟨⟨s / 2, by constructor <;> linarith⟩⟩
    obtain ⟨⟨t, ht⟩, hEt⟩ := hE.elim_directed_cover (fun t : Ioo 0 s => D (K 0) (P 0) t)
      (fun t => C0.nhd _ t.property.1 (t.property.2.trans hsh)) (by
        rintro q hq
        rcases hEV hq with h | ⟨z, hz, rfl⟩
        · exact mem_iUnion.2 ⟨⟨s / 2, by constructor <;> linarith⟩, .inl h⟩
        · exact mem_iUnion.2 ⟨⟨(z.im + s) / 2, by constructor <;> linarith [hz.1, hz.2]⟩,
            .inr ⟨z, ⟨hz.1, by change z.im < (z.im + s) / 2; linarith [hz.2]⟩, rfl⟩⟩)
      (Monotone.directed_le fun a b hab => D_mono hab)
    have ht1 := ht.1; have ht2 := ht.2
    have hc2 := C.isCompact_Dc (t := t / 2) (by linarith) (by linarith)
    have hsub2 : Dc (K 0) (cv P J χ 0) (t / 2) ⊆ D (K 0) (cv P J χ 0) (s / 2) :=
      Dc_subset_D (by linarith)
    have e : D (K 0) (cv P J χ 0) (s / 2) ∩ F^[p] ⁻¹' E =
      Dc (K 0) (cv P J χ 0) (t / 2) ∩ F^[p] ⁻¹' E := by
      refine Subset.antisymm ?_ (inter_subset_inter_left _ hsub2)
      rintro q ⟨hq | ⟨z, hz, rfl⟩, hqE⟩
      · exact ⟨.inl hq, hqE⟩
      · obtain ⟨e1, e2, e3⟩ := hmemD z hz
        have h3 := hEt hqE
        rw [e1] at h3
        have h4 := (C0.mem_D e2 (by linarith : t ≤ h 0 / 2)).1 h3
        exact ⟨.inr ⟨z, ⟨hz.1, by linarith⟩, rfl⟩, hqE⟩
    rw [e]
    exact hc2.of_isClosed_subset
      ((hcontF.mono (hsub2.trans D_subset_Dc)).preimage_isClosed_of_isClosed
      hc2.isClosed hE.isClosed) inter_subset_left
  · -- two preimages
    rintro w ⟨hw, hwK⟩
    obtain ⟨z, hz, rfl⟩ := hw.resolve_left hwK
    have e0 : (z / 2).im = z.im / 2 := by simp
    have hz2 : z / 2 ∈ S (s / 2) := ⟨by rw [e0]; linarith [hz.1], by rw [e0]; linarith [hz.2]⟩
    have hz3 : z / 2 + ((1 / 2 : ℝ) : ℂ) ∈ S (s / 2) := by simpa [S] using hz2
    have e : D (K 0) (cv P J χ 0) (s / 2) ∩ F^[p] ⁻¹' {P 0 z}
        = {cv P J χ 0 (z / 2), cv P J χ 0 (z / 2 + ((1 / 2 : ℝ) : ℂ))} := by
      ext q; constructor
      · rintro ⟨hq | ⟨u, hu, rfl⟩, hqE⟩
        · exact absurd (himgK ▸ ⟨q, hq, hqE⟩) hwK
        · obtain ⟨e1, e2, e3⟩ := hmemD u hu
          rw [mem_preimage, e1, mem_singleton_iff] at hqE
          obtain ⟨n, hn⟩ := C0.inj _ (S_mono hsh.le hz) _ e2 hqE.symm
          have hper := fun v hv => per_eq (E := cv P J χ 0) (m := s / 2)
            (fun v hv => C.period v (S_mono hs2.le hv)) (z := v) hv
          rcases Int.even_or_odd' n with ⟨l, rfl | rfl⟩
          · left
            rw [← hper _ hz2 l]; congr 1; push_cast at hn; linear_combination hn / 2
          · right
            rw [mem_singleton_iff, ← hper _ hz3 l]; congr 1; push_cast at hn ⊢
            linear_combination hn / 2
      · rintro (rfl | hq)
        · refine ⟨.inr ⟨_, hz2, rfl⟩, ?_⟩
          rw [mem_preimage, (hmemD _ hz2).1, mem_singleton_iff]; congr 1; ring
        · rw [mem_singleton_iff] at hq; subst hq
          refine ⟨.inr ⟨_, hz3, rfl⟩, ?_⟩
          rw [mem_preimage, (hmemD _ hz3).1, mem_singleton_iff, ← C0.period z (S_mono hsh.le hz)]
          congr 1; push_cast; ring
    rw [e, ncard_pair]
    intro heq
    obtain ⟨n, hn⟩ := C.inj _ (S_mono hs2.le hz2) _ (S_mono hs2.le hz3) heq
    have h3 := congrArg Complex.re hn
    simp only [add_re, intCast_re, ofReal_re] at h3
    have h4 : (1 : ℝ) = 2 * n := by linarith
    have h5 : (1 : ℤ) = 2 * n := by exact_mod_cast h4
    omega
  · exact pulled_collar_modulus hQ A B h1 hs20 hs2 C
  · -- the intermediate images
    intro i hi1 hip
    have hdegi : ((deg i : ℕ) : ℝ) = 1 := by simp [deg, show i ≠ 0 by omega]
    obtain ⟨y, hy⟩ := (A.collar i hip).conn.nonempty
    have hW := component_eq hQ A B hip hs0 hsh hy
    rw [hdegi, div_one] at hW
    have hqi := B.qc i hip
    rw [hdegi, div_one] at hqi
    have hWsub : D (K i) (cv P J χ i) s ⊆ D (K i) (P i) (ν / 3) := by
      rintro q (hq | ⟨z, hz, rfl⟩)
      · exact .inl hq
      · refine .inr ⟨_, ⟨?_, ?_⟩, rfl⟩
        · exact ((B.hol i hip).maps _ ((hQ.homeo _ _ _ _ hqi).maps ⟨hz.1, by linarith [hz.2]⟩)).1
        · exact ha κ (h 0) (h i) (m i) (χ i) (J i) h1 (h2.trans (min_le_left _ _)) h0 hqi
            (B.hol i hip) z hz.1 hz.2.le
    refine Subset.trans ?_ hWsub
    rw [← hW]
    have hiter : ∀ q, ∀ l, F^[l] (F^[i] q) = F^[l + i] q := fun q l =>
      (Function.iterate_add_apply F l i q).symm
    have hc : IsPreconnected (F^[i] '' D (K 0) (cv P J χ 0) (s / 2)) :=
      (C.isConnected_D hs20 hs2.le).isPreconnected.image _ ((A.contOn i).mono fun q hq l hl =>
        horb q (D_subset_Dc hq) l (by omega))
    refine hc.subset_connectedComponentIn ?_ ?_
    · have := A.iter (i := 0) i (by omega)
      rw [zero_add] at this
      exact image_mono subset_union_left (this.symm.subset hy)
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨fun l hl => ?_, ?_⟩
      · rw [hiter]; exact horb q (D_subset_Dc hq) _ (by omega)
      · rw [hiter, show p - i + i = p by omega]
        have : q ∈ connectedComponentIn (pre F U' p (D (K 0) (P 0) s)) x := by rw [hV']; exact hq
        exact (connectedComponentIn_subset _ _ this).2
  · intro i hi1 hip
    exact (A.disj i hip 0 A.p_pos (by omega)).mono (D_mono (by linarith [hh i hip])) (D_mono hsh.le)
  · intro i j hi1 hip hj1 hjp hij
    exact (A.disj i hip j hjp hij).mono (D_mono (by linarith [hh i hip]))
      (D_mono (by linarith [hh j hjp]))

/-! ## 6.4 Proposition 6.1 -/

/-- The hypotheses (a) and (c) of Section 6 on `F = f_c ∘ φ`, with the annular covers of its cycle
and the pullbacks of
dilatation `κ`. The paper takes `φ` to be a diffeomorphism that is holomorphic near `0`; a
homeomorphism is enough here. The
marking (b) enters Proposition 6.1 only through Lemma 6.3 and through the bound `κ` for the
dilatation of the pullbacks. -/
structure PolyPair (Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop) (c : ℂ) (φ : ℂ ≃ₜ ℂ) (p : ℕ) (κ ε : ℝ)
    (K : ℕ → Set ℂ) (h : ℕ → ℝ)
    (P χ J : ℕ → ℂ → ℂ) (m : ℕ → ℝ) : Prop where
  c_lt : ‖c‖ < 4
  fix : φ 0 = 0
  dom : closure ((fun z => f c (φ z)) ⁻¹' ball 0 8) ⊆ ball 0 8
  cycle : ∀ i < p, K i ⊆ ball 0 5
  zero_mem : (0 : ℂ) ∈ K 0
  funnels : Funnels (fun z => f c (φ z)) ((fun z => f c (φ z)) ⁻¹' ball 0 8) (ball 0 8) p K h P
  pull : Pull Q (fun z => f c (φ z)) ((fun z => f c (φ z)) ⁻¹' ball 0 8) p h P κ χ J m
  supp : ∀ z, φ z ≠ z → infDist z (K 0) ≤ ε * diam (K 0)

/-- **Lemma 6.3** (NEW, from linear amplification, Theorem 3.1 of [Jas26a]): the heights are at
least an absolute `ν > 0`.
`Marked c φ p κ` stands for (b): "`F = f_c ∘ φ` is marked up to time `8p`, with dilatation `κ`".

SUPERSEDED. The predicate `Marked` does not mention the cycle `K`, but the marking in the paper is
a marking of the cycle. The
correct form is `PlanarPairs.Lemma63K`, proved in `PlanarPairs.lemma63K`. This definition stays
because
`Height.proposition_6_1` uses `proposition_6_1` below with a relation that contains the needed
lower bound. -/
def Lemma63 (Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop) (Marked : ℂ → (ℂ ≃ₜ ℂ) → ℕ → ℝ → Prop) : Prop :=
  ∃ ν > 0, ∀ c φ p κ ε K h P χ J m, PolyPair Q c φ p κ ε K h P χ J m → Marked c φ p κ → 2 ≤ p → 1
      ≤ κ → κ ≤ 1.05 →
    ∀ i < p, ν ≤ h i

/-- The conclusion of Proposition 6.1 for the disks `V' ⋐ V`. -/
structure Recovered (c : ℂ) (p : ℕ) (K₀ : Set ℂ) (m₀ b Ds : ℝ) (V V' : Set ℂ) : Prop where
  disk : IsDisk V
  disk' : IsDisk V'
  compact : IsCompact (closure V')
  sub : closure V' ⊆ V
  sub8 : V ⊆ ball 0 8
  proper : ProperTwo (f c)^[p] V' V K₀
  mod_ge : ModGE V (closure V') m₀
  diam_le : diam V ≤ Ds * diam K₀
  nbhd : {z | infDist z K₀ ≤ b * diam K₀} ⊆ V'
  images8 : ∀ i, 1 ≤ i → i < p → (f c)^[i] '' V' ⊆ ball 0 8
  disj : ∀ i, 1 ≤ i → i < p → Disjoint ((f c)^[i] '' V') V
  disj' :
    ∀ i j,
      1 ≤ i → i < p → 1 ≤ j → j < p → i ≠ j → Disjoint ((f c)^[i] '' V') ((f c)^[j] '' V')

/-- **Proposition 6.1.** There are absolute `κ* > 1`, `m₀, b, D* > 0` such that every `F = f_c ∘
φ` as in Section 6 with `p ≥ 2`,
`κ ≤ κ*` and `ε < b` gives disks `V' ⋐ V` on which `f_c^p` itself is proper of degree two, with
definite modulus.
SUPERSEDED as a statement of Proposition 6.1, because of the hypothesis `Lemma63` (see there): use
`PlanarPairs.prop61`, or
`Height.proposition_6_1` for given covering data. The proof here is still the one that is used.
Hypotheses: `QCFacts` (ACCEPTED), Lemma 6.3 (NEW), and the covering data in `PolyPair` (ACCEPTED).
The constants are chosen
in the order of the paper: `ν`; then `s`, `δ`, `κ_ν`; then `κ* = min κ_ν 1.05`, `m₀ = δ/2`, `b =
e^{-8π/s}/2`,
`D* = 2 e^{4πs + 2π/s}`. -/
theorem proposition_6_1 {Q} (hQ : QCFacts Q) {Marked : ℂ → (ℂ ≃ₜ ℂ) → ℕ → ℝ → Prop}
    (h63 : Lemma63 Q Marked) :
    ∃ κs > 1, ∃ m₀ > 0, ∃ b > 0, ∃ Ds > 0, ∀ c φ p κ ε K h P χ J m, PolyPair Q c φ p κ ε K h P χ J
        m →
      Marked c φ p κ → 2 ≤ p → 1 ≤ κ → κ ≤ κs → ε < b → ∃ V V', Recovered c p (K 0)
          m₀ b Ds V V' := by
  have hpi := Real.pi_pos
  obtain ⟨ν, hν, h63⟩ := h63
  obtain ⟨s, hs, δ, hδ, hδs, κν, hκν, h64⟩ := lemma_6_4 hQ hν
  have hs0 := hs.1
  have hsν := hs.2
  refine ⟨min κν 1.05, lt_min hκν (by norm_num), δ / 2, by positivity, 1 / 2 * Real.exp (-(8 * π /
      s)), by positivity,
    2 * Real.exp (4 * π * s + 2 * π / s), by positivity, ?_⟩
  intro c φ p κ ε K h P χ J m H hM hp hκ1 hκ hε
  have hκ2 : κ ≤ 1.05 := hκ.trans (min_le_right _ _)
  have hh := h63 c φ p κ ε K h P χ J m H hM hp hκ1 hκ2
  set F : ℂ → ℂ := fun z => f c (φ z) with hF
  have A := H.funnels
  have R := h64 F _ _ p K h P κ χ J m A H.pull hκ1 (hκ.trans (min_le_left _ _)) hh 0 H.zero_mem
  set V := D (K 0) (P 0) s
  set V' := connectedComponentIn (pre F (F ⁻¹' ball 0 8) p V) 0
  have C0 := A.collar 0 A.p_pos
  have h0 := hh 0 A.p_pos
  have hd0 : DifferentiableOn ℂ (P 0) (S (h 0 / 2)) := (A.holo 0 A.p_pos).mono (S_mono (by
      linarith))
  have hD8 : ∀ i < p, ∀ t ≤ h i, D (K i) (P i) t ⊆ ball 0 8 := by
    rintro i hi t ht q (hq | ⟨z, hz, rfl⟩)
    · exact A.sub (A.dom i hi hq)
    · exact (A.maps i hi (S_mono ht hz)).1
  have hV8 : V ⊆ ball 0 8 := hD8 0 A.p_pos s (by linarith)
  have hV'V : V' ⊆ V := subset_closure.trans R.sub
  have hV'b : Bornology.IsBounded V' := isBounded_ball.subset (hV'V.trans hV8)
  have hKc := C0.compact
  have hdiam : 0 ≤ diam (K 0) := diam_nonneg
  -- the definite neighborhood of `K 0`
  have hnb : {z | infDist z (K 0) ≤ 1 / 2 * Real.exp (-(8 * π / s)) * diam (K 0)} ⊆ V' := by
    intro z hz
    rcases hdiam.eq_or_lt with h1 | h1
    · rw [mem_ofPred_eq, ← h1, mul_zero] at hz
      have h2 : infDist z (K 0) = 0 := le_antisymm hz infDist_nonneg
      exact R.core ((hKc.isClosed.mem_iff_infDist_zero C0.conn.nonempty).2 h2)
    · by_contra hzV
      obtain ⟨m', hm', hmod⟩ := R.mod_core
      have hμ : 0 < s / (2 * κ) := by positivity
      have h2 := modGE_of_isMod R.disk'.1 hV'b R.core hKc C0.conn hmod
      have h3 : 1 / 2 * Real.exp (-(2 * π / (s / (2 * κ)))) * diam (K 0) ≤ infDist z (K 0) := by
        refine (le_infDist C0.conn.nonempty).2 fun x hx => ?_
        rw [dist_eq_norm]
        exact circle_estimate hV'b R.core C0.conn.isPreconnected hμ (h2.mono hm') hx hzV
      have h4 : Real.exp (-(8 * π / s)) < Real.exp (-(2 * π / (s / (2 * κ)))) := by
        refine Real.exp_lt_exp.2 (neg_lt_neg ?_)
        have e : 2 * π / (s / (2 * κ)) = 4 * π * κ / s := by field_simp; ring
        rw [e]; exact div_lt_div_of_pos_right (by nlinarith) hs0
      have h5 : 1 / 2 * Real.exp (-(8 * π / s)) * diam (K 0)
          < 1 / 2 * Real.exp (-(2 * π / (s / (2 * κ)))) * diam (K 0) := by gcongr
      have h6 : infDist z (K 0) ≤ _ := hz
      linarith
  -- `V'` contains the support of `φ`
  have hsupp : ∀ z, φ z ≠ z → z ∈ V' := fun z hz => hnb (by
    refine (H.supp z hz).trans ?_
    gcongr)
  have hφV : φ '' V' = V' := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      by_contra h1
      have h2 : φ (φ z) = φ z := by by_contra h3; exact h1 (hsupp _ h3)
      have h3 := φ.injective h2
      rw [h3] at h1; exact h1 hz
    · intro z hz
      obtain ⟨w, rfl⟩ := φ.surjective z
      by_cases h1 : φ w = w
      · exact ⟨w, by rwa [h1] at hz, rfl⟩
      · exact ⟨w, hsupp w h1, rfl⟩
  -- the iterates of `F` and of `f_c`
  have hit : ∀ i, 1 ≤ i → i ≤ p → ∀ z ∈ V', F^[i] z = (f c)^[i] (φ z) := by
    intro i hi1
    induction i, hi1 using Nat.le_induction with
    | base => intro _ z _; rfl
    | succ i hi1 ih =>
      intro hip z hz
      have h1 : F^[i] z ∉ V := fun h2 =>
        disjoint_left.1 (R.disj i hi1 (by omega)) (R.images i hi1 (by omega) ⟨z, hz, rfl⟩) h2
      have h2 : φ (F^[i] z) = F^[i] z := by by_contra h3; exact h1 (hV'V (hsupp _ h3))
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih (by omega) z hz]
      change f c (φ (F^[i] z)) = _
      rw [h2]
  have himg : ∀ i, 1 ≤ i → i ≤ p → (f c)^[i] '' V' = F^[i] '' V' := by
    intro i hi1 hip
    conv_lhs => rw [← hφV]
    rw [image_image]
    exact image_congr fun z hz => (hit i hi1 hip z hz).symm
  have hsub : ∀ i, 1 ≤ i → i < p → (f c)^[i] '' V' ⊆ D (K i) (P i) (ν / 3) := fun i hi1 hip => by
    rw [himg i hi1 hip.le]; exact R.images i hi1 hip
  have hpre : ∀ E : Set ℂ, V' ∩ (f c)^[p] ⁻¹' E = φ '' (V' ∩ F^[p] ⁻¹' E) := by
    intro E; ext q; constructor
    · rintro ⟨hq, hqE⟩
      obtain ⟨z, hz, rfl⟩ := hφV.symm.subset hq
      exact ⟨z, ⟨hz, by rw [mem_preimage, hit p (by omega) le_rfl z hz]; exact hqE⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzE⟩, rfl⟩
      refine ⟨hφV.subset ⟨z, hz, rfl⟩, ?_⟩
      rw [mem_preimage, ← hit p (by omega) le_rfl z hz]; exact hzE
  have hfc : Continuous (f c)^[p] := (by unfold f; fun_prop : Continuous (f c)).iterate p
  refine ⟨V, V', R.disk, R.disk', R.compact, R.sub, hV8,
    ⟨hfc.continuousOn, by rw [himg p (by omega) le_rfl]; exact R.proper.image, fun E hE hEc => ?_,
        fun w hw => ?_⟩,
    R.mod_ge, ?_, hnb, fun i h1 h2 => (hsub i h1 h2).trans (hD8 i h2 _ (by linarith [hh i h2])),
    fun i h1 h2 => (R.disj i h1 h2).mono_left (hsub i h1 h2),
    fun i j h1 h2 h3 h4 h5 => (R.disj' i j h1 h2 h3 h4 h5).mono (hsub i h1 h2) (hsub j h3 h4)⟩
  · rw [hpre]; exact (R.proper.proper E hE hEc).image φ.continuous
  · rw [hpre, ncard_image_of_injective _ φ.injective]; exact R.proper.two w hw
  · -- the bound for the diameter of `V`
    have h2s : 2 * s < h 0 / 2 := by linarith
    have hcc := C0.isCompact_Dc hs0 (by linarith : s < h 0 / 2)
    have hbig : Bornology.IsBounded (D (K 0) (P 0) (2 * s)) :=
      isBounded_ball.subset (hD8 0 A.p_pos (2 * s) (by linarith))
    have hgap : ModGE (D (K 0) (P 0) (2 * s)) V s := by
      have := C0.modGE hd0 (a := s) (b := 2 * s) hs0.le h2s.le (L := V) D_subset_Dc
      rwa [show 2 * s - s = s by ring] at this
    have hVpre : IsPreconnected V := R.disk.2.1.isPreconnected
    -- for every radius `r` larger than `diam (K 0)`
    have key : ∀ r > diam (K 0), 1 / 2 * Real.exp (-(2 * π / s)) * diam V ≤ Real.exp (4 * π * s)
        * r := by
      intro r hr
      have hr0 : 0 < r := hdiam.trans_lt hr
      by_contra! hlt
      have hball : ball (0 : ℂ) (1 / 2 * Real.exp (-(2 * π / s)) * diam V) ⊆ D (K 0) (P 0) (2 * s)
          := by
        intro y hy
        by_contra hyn
        have h1 := circle_estimate hbig (D_mono (by linarith)) hVpre hs0 hgap (x := 0)
            (.inl H.zero_mem) hyn
        rw [mem_ball, dist_eq_norm] at hy
        linarith
      have h1 := C0.round hd0 (by linarith : 0 < 2 * s) h2s (x := 0) hr0 (fun z hz => by
        rw [mem_closedBall]; exact (dist_le_diam_of_mem hKc.isBounded hz H.zero_mem).trans hr.le)
            hball
      rw [show 2 * π * (2 * s) = 4 * π * s by ring] at h1
      linarith
    have h1 : 1 / 2 * Real.exp (-(2 * π / s)) * diam V ≤ Real.exp (4 * π * s) * diam (K 0) := by
      have ht : Tendsto (fun r => Real.exp (4 * π * s) * r) (𝓝[>] diam (K 0)) (𝓝 (Real.exp (4 * π
          * s) * diam (K 0))) :=
        ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with r hr using key r hr)
    have h2 : Real.exp (2 * π / s) * Real.exp (-(2 * π / s)) = 1 := by rw [← Real.exp_add]; simp
    calc diam V = 2 * Real.exp (2 * π / s) * (1 / 2 * Real.exp (-(2 * π / s)) * diam V) := by
          linear_combination (-diam V) * h2
      _ ≤ 2 * Real.exp (2 * π / s) * (Real.exp (4 * π * s) * diam (K 0)) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring

/-!
## The hypotheses on funnels and pullbacks for `z ↦ z²`

Here `K 0` is the closed unit disk and `p = 1`.
-/

/-- The covering map of the round annuli around the unit disk. -/
noncomputable def ex (z : ℂ) : ℂ := exp (-(2 * π * I) * z)

lemma norm_ex (z : ℂ) : ‖ex z‖ = Real.exp (2 * π * z.im) := by
  rw [ex, Complex.norm_exp]; congr 1; simp

lemma ex_inj {z w : ℂ} (h : ex z = ex w) : ∃ n : ℤ, w = z + n := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact mul_left_cancel₀ h2 (by linear_combination hn)

lemma ex_surj {w : ℂ} (hw : w ≠ 0) : ∃ z, ex z = w := by
  refine ⟨log w / (-(2 * π * I)), ?_⟩
  have h2 : (-(2 * π * I) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [ex, mul_div_cancel₀ _ h2, exp_log hw]

lemma collar_ex (H : ℝ) : Collar (closedBall 0 1) ex H :=
  by
  have hpi := Real.pi_pos
  have hc : Continuous ex := by unfold ex; fun_prop
  refine
    ⟨isCompact_closedBall 0 1,
      (convex_closedBall 0 1).isConnected (nonempty_closedBall.2 zero_le_one),
      hc.continuousOn, fun O _ hO => ?_, fun z _ => ?_, fun z _ w _ h => ex_inj h,
      fun z hz h => ?_, fun t ht _ => ?_, fun O hO hKO => ?_⟩
  · have h2 : (-(2 * π * I) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have : ex '' O = exp '' ((fun z => -(2 * π * I) * z) '' O) := by rw [image_image]; rfl
    rw [this]
    exact isOpenMap_exp _ ((Homeomorph.mulLeft₀ _ h2).isOpenMap _ hO)
  · rw [ex, ex, exp_eq_exp_iff_exists_int]; exact ⟨-1, by push_cast; ring⟩
  · rw [mem_closedBall_zero_iff, norm_ex, Real.exp_le_one_iff] at h
    have := mul_pos (by positivity : 0 < 2 * π) hz.1
    linarith
  · have : closedBall (0 : ℂ) 1 ∪ ex '' S t = ball 0 (Real.exp (2 * π * t)) :=
      by
      ext w; rw [mem_union, mem_closedBall_zero_iff, mem_ball_zero_iff]
      constructor
      · rintro (h | ⟨z, hz, rfl⟩)
        · exact h.trans_lt (Real.one_lt_exp_iff.2 (by positivity))
        · rw [norm_ex]; exact Real.exp_lt_exp.2 (by have := hz.2; gcongr)
      · intro h
        by_cases h1 : ‖w‖ ≤ 1
        · exact .inl h1
        push Not at h1
        obtain ⟨z, rfl⟩ := ex_surj (norm_pos_iff.1 (by linarith : 0 < ‖w‖))
        rw [norm_ex] at h h1
        have h2 := Real.exp_lt_exp.1 h
        have h3 := Real.one_lt_exp_iff.1 h1
        exact .inr ⟨z, ⟨by by_contra! h4; nlinarith, by by_contra! h4; nlinarith⟩, rfl⟩
    rw [this]; exact isOpen_ball
  · obtain ⟨d, hd, h1⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO hKO
    refine
      ⟨Real.log (1 + d) / (2 * π), div_pos (Real.log_pos (by linarith)) (by positivity),
        fun z hz hzd => h1 ?_⟩
    rw [lt_div_iff₀ (by positivity), Real.lt_log_iff_exp_lt (by linarith), mul_comm, ←
      norm_ex] at hzd
    rw [thickening_closedBall hd zero_le_one, mem_ball_zero_iff]; linarith

end MLC.Funnel
