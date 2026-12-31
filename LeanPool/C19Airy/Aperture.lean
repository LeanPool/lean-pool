/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.Preparation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A smooth even spectral aperture -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest UnitAddTorus MeasureTheory
open scoped ComplexConjugate Ehrenfest

/-- The cosine gate excludes the other zero of the sine chart. The band gate
is one in the inner sine band and vanishes beyond the outer sine band. -/
def chartGate (radius edge : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (2 * z.re) *
    Real.smoothTransition ((edge ^ 2 - z.im ^ 2) / (edge ^ 2 - radius ^ 2))

theorem chartGate_conj (radius edge : ℝ) (z : ℂ) :
    chartGate radius edge (conj z) = chartGate radius edge z := by
  simp [chartGate]

theorem chartGate_interior {radius edge : ℝ} {z : ℂ}
    (hgap : radius ^ 2 < edge ^ 2) (hre : 1 / 2 ≤ z.re) (him : z.im ^ 2 ≤ radius ^ 2) :
    chartGate radius edge z = 1 := by
  unfold chartGate
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hgap)).mpr (by linarith)),
    mul_one]

theorem chartGate_band {radius edge : ℝ} {z : ℂ}
    (hgap : radius ^ 2 < edge ^ 2) (hgate : chartGate radius edge z ≠ 0) :
    0 < z.re ∧ z.im ^ 2 < edge ^ 2 := by
  have h := mul_ne_zero_iff.mp hgate
  have hl : 0 < 2 * z.re :=
    lt_of_not_ge (fun hn => h.1 (Real.smoothTransition.zero_of_nonpos hn))
  have hr : 0 < (edge ^ 2 - z.im ^ 2) / (edge ^ 2 - radius ^ 2) :=
    lt_of_not_ge (fun hn => h.2 (Real.smoothTransition.zero_of_nonpos hn))
  exact ⟨by linarith, by
    have hn := (div_pos_iff_of_pos_right (sub_pos.mpr hgap)).mp hr
    linarith⟩

theorem chartGate_continuous (radius edge : ℝ) : Continuous (chartGate radius edge) :=
  (Real.smoothTransition.continuous.comp (continuous_const.mul Complex.continuous_re)).mul
    (Real.smoothTransition.continuous.comp
      ((continuous_const.sub (Complex.continuous_im.pow 2)).div_const _))

/-- An explicit product aperture. The radius of each transverse factor can
be smaller than the axial radius, without changing the phase preparation. -/
def chartAperture (radius edge : Fin 3 → ℝ) : Spectrum :=
  ⟨fun x => ∏ a : Fin 3, (chartGate (radius a) (edge a) (axisCharacter a x) : ℂ),
    continuous_finsetProd _ fun a _ => Complex.continuous_ofReal.comp
      ((chartGate_continuous (radius a) (edge a)).comp (axisCharacter a).continuous)⟩

theorem axisCharacter_neg (a : Fin 3) (x : Torus) :
    axisCharacter a (-x) = conj (axisCharacter a x) := by
  obtain ⟨u, rfl⟩ := torus_lift_surjective x
  have hn : -toTorus u = toTorus (-u) := by
    funext b
    exact (QuotientAddGroup.mk_neg _ _).symm
  rw [hn, axisCharacter_on_lift, axisCharacter_on_lift, ← phase_neg]
  congr 1
  change 2 * Real.pi * (-u a) = -(2 * Real.pi * u a)
  ring

theorem chartAperture_even (radius edge : Fin 3 → ℝ) (x : Torus) :
    chartAperture radius edge (-x) = chartAperture radius edge x := by
  change (∏ a : Fin 3, (chartGate (radius a) (edge a) (axisCharacter a (-x)) : ℂ)) = _
  simp_rw [axisCharacter_neg, chartGate_conj]
  rfl

theorem smooth_transition_derivative :
    Continuous (deriv Real.smoothTransition) := by
  exact (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one

/-- Coordinate-axis phase derivative rate of a torus character. -/
def characterRate (a b : Fin 3) : ℂ :=
  Complex.I * ((2 * Real.pi * (((Pi.single a (1 : ℤ) : Fin 3 → ℤ) b : ℤ) : ℝ) : ℝ) : ℂ)

/-- Directional derivative of the real chart gate with respect to a complex phase. -/
def chartGateSlope (radius edge : ℝ) (z dz : ℂ) : ℝ :=
  deriv Real.smoothTransition (2 * z.re) * (2 * dz.re) *
    Real.smoothTransition ((edge ^ 2 - z.im ^ 2) / (edge ^ 2 - radius ^ 2)) +
  Real.smoothTransition (2 * z.re) *
    (deriv Real.smoothTransition ((edge ^ 2 - z.im ^ 2) / (edge ^ 2 - radius ^ 2)) *
      (-(2 * z.im * dz.im) / (edge ^ 2 - radius ^ 2)))

theorem gate_slope_continuous (radius edge : ℝ) :
    Continuous (fun (z : ℂ × ℂ) => chartGateSlope radius edge z.1 z.2) := by
  unfold chartGateSlope
  have hr := Complex.continuous_re.comp (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ))
  have hi := Complex.continuous_im.comp (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ))
  have hdr := Complex.continuous_re.comp (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ))
  have hdi := Complex.continuous_im.comp (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ))
  have hl := (continuous_const : Continuous (fun _ : ℂ × ℂ => (2 : ℝ))).mul hr
  have hc : Continuous (fun _ : ℂ × ℂ => edge ^ 2) := continuous_const
  have hu := (hc.sub (hi.pow 2)).div_const (edge ^ 2 - radius ^ 2)
  exact ((smooth_transition_derivative.comp hl).mul (continuous_const.mul hdr) |>.mul
    (Real.smoothTransition.continuous.comp hu)).add
    ((Real.smoothTransition.continuous.comp hl).mul
      ((smooth_transition_derivative.comp hu).mul
        (((continuous_const.mul hi).mul hdi).neg.div_const _)))

theorem chartGate_along (radius edge : ℝ) (a b : Fin 3) (x : Torus) (t : ℝ) :
    HasDerivAt (fun u => chartGate radius edge (axisCharacter a (axisShift b u x)))
      (chartGateSlope radius edge (axisCharacter a (axisShift b t x))
        (axisCharacter a (axisShift b t x) * characterRate a b)) t := by
  have hc := character_along a b t x
  let z := axisCharacter a (axisShift b t x)
  let dz := z * characterRate a b
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
  have hl : HasDerivAt (fun u => 2 * (axisCharacter a (axisShift b u x)).re) (2 * dz.re) t :=
    hr.const_mul 2
  have hu : HasDerivAt (fun u =>
      (edge ^ 2 - (axisCharacter a (axisShift b u x)).im ^ 2) / (edge ^ 2 - radius ^ 2))
      (-(2 * z.im * dz.im) / (edge ^ 2 - radius ^ 2)) t := by
    convert ((hi.pow 2).const_sub (edge ^ 2)).div_const (edge ^ 2 - radius ^ 2) using 1 <;>
      simp [z, dz, characterRate]
  have hd (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) x).hasDerivAt
  exact ((hd _).comp t hl).mul ((hd _).comp t hu)

/-- Single-axis factor of the compact spectral chart aperture. -/
def apertureFactor (radius edge : ℝ) (a : Fin 3) : Spectrum :=
  ⟨fun x => (chartGate radius edge (axisCharacter a x) : ℂ),
    Complex.continuous_ofReal.comp ((chartGate_continuous radius edge).comp
      (axisCharacter a).continuous)⟩

/-- Axis-smoothness certificate for one chart-aperture factor. -/
def apertureFactorSmooth (radius edge : ℝ) (a b : Fin 3) :
    AxisSmooth b (apertureFactor radius edge a) := by
  let k := fun x : Torus => (axisCharacter a x, axisCharacter a x * characterRate a b)
  let L := fun z : ℂ × ℂ => (chartGateSlope radius edge z.1 z.2 : ℂ)
  have hk : Continuous k :=
    (axisCharacter a).continuous.prodMk ((axisCharacter a).continuous.mul continuous_const)
  have hL : Continuous L :=
    Complex.continuous_ofReal.comp (gate_slope_continuous radius edge)
  refine ⟨⟨L ∘ k, hL.comp hk⟩, ?_⟩
  intro x t
  exact (chartGate_along radius edge a b x t).ofReal_comp

/-- Product rule for axis-smooth spectral factors. -/
def smoothMul (a : Fin 3) {F G : Spectrum} (hF : AxisSmooth a F)
    (hG : AxisSmooth a G) : AxisSmooth a (F * G) :=
  ⟨hF.slope * G + F * hG.slope, fun x t => (hF.along x t).mul (hG.along x t)⟩

/-- Axis smoothness of the complete chart aperture. -/
def chartApertureSmooth (radius edge : Fin 3 → ℝ) (a : Fin 3) :
    AxisSmooth a (chartAperture radius edge) := by
  let f := fun b => apertureFactor (radius b) (edge b) b
  have h : chartAperture radius edge = f 0 * f 1 * f 2 := by
    ext x
    change (∏ b : Fin 3, (chartGate (radius b) (edge b) (axisCharacter b x) : ℂ)) =
      f 0 x * f 1 x * f 2 x
    rw [Fin.prod_univ_three]
    rfl
  rw [h]
  exact smoothMul a (smoothMul a (apertureFactorSmooth _ _ 0 a)
    (apertureFactorSmooth _ _ 1 a)) (apertureFactorSmooth _ _ 2 a)

/-- The compact product aperture multiplied by its prescribed cubic phase. -/
def aperturePacket (axis : Fin 3) (strength : ℝ) (radius edge : Fin 3 → ℝ) : Spectrum :=
  periodicCubic axis strength (chartAperture radius edge)

theorem aperture_packet_center (dt : ℝ) (hs : StableStep dt) (axis direction : Fin 3)
    (strength : ℝ) (radius edge : Fin 3 → ℝ) (n : ℕ) :
    center direction (packetAt dt (aperturePacket axis strength radius edge) n) =
      center direction (packetAt dt (aperturePacket axis strength radius edge) 0) :=
  periodicCubic_center_fixed dt hs axis direction strength
    (chartApertureSmooth radius edge direction)
    (fun x => by rw [chartAperture_even]) n

theorem aperture_packet_at_zero (axis : Fin 3) (strength : ℝ)
    (radius edge : Fin 3 → ℝ) (h : ∀ b, radius b ^ 2 < edge b ^ 2) :
    aperturePacket axis strength radius edge 0 = 1 := by
  have hzero : toTorus 0 = 0 := by
    funext b
    exact QuotientAddGroup.mk_zero _
  have hone (b : Fin 3) : axisCharacter b 0 = 1 := by
    rw [← hzero, axisCharacter_on_lift]
    simp [phase]
  change (chartAperture radius edge) 0 * phase (strength * (axisCharacter axis 0).im ^ 3) = 1
  rw [hone]
  simp only [Complex.one_im, zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero]
  have hz : phase 0 = 1 := by simp [phase]
  rw [hz, mul_one]
  change (∏ b : Fin 3, (chartGate (radius b) (edge b) (axisCharacter b 0) : ℂ)) = 1
  apply Finset.prod_eq_one
  intro b _
  rw [hone, chartGate_interior (h b) (by norm_num) (by simpa using sq_nonneg (radius b))]
  norm_cast

theorem aperture_packet_weight_pos (axis : Fin 3) (strength : ℝ)
    (radius edge : Fin 3 → ℝ) (h : ∀ b, radius b ^ 2 < edge b ^ 2) :
    0 < weight (aperturePacket axis strength radius edge) := by
  let F := aperturePacket axis strength radius edge
  let f := fun x : Torus => Complex.normSq (F x)
  have hc : Continuous f := Complex.continuous_normSq.comp F.continuous
  unfold weight
  change 0 < ∫ x, f x
  apply integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc
    (continuous_integrable hc) (fun x => Complex.normSq_nonneg _)
  simp [f, F, aperture_packet_at_zero axis strength radius edge h]

end
end C19Airy
