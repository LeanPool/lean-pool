/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Ehrenfest.Spectral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Group.Integral

/-! # The site position and the bond momentum of one Fourier packet -/

@[expose] public section

namespace Ehrenfest

noncomputable section

open LeanEinstein.V37Substrate Stage1Native.SharedAction UnitAddTorus MeasureTheory
open scoped ComplexConjugate

/-- Shift a spectral point by a number of turns along the selected axis. -/
def axisShift (a : Fin 3) (t : ℝ) (x : Torus) : Torus :=
  x + toTorus (Pi.single a t)

@[simp] theorem axisShift_zero (a : Fin 3) (x : Torus) : axisShift a 0 x = x := by
  have h : toTorus 0 = 0 := by
    funext b
    change ((0 : ℝ) : UnitAddCircle) = 0
    exact QuotientAddGroup.mk_zero _
  rw [axisShift, Pi.single_zero, h, add_zero]

theorem continuous_axisShift (a : Fin 3) (t : ℝ) : Continuous (axisShift a t) :=
  continuous_id.add continuous_const

private theorem monomial_add_point (s : CubicSite) (x y : Torus) :
    mFourier s (x + y) = mFourier s x * mFourier s y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, AddCircle.fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem monomial_axis_lift (s : CubicSite) (a : Fin 3) (t : ℝ) :
    mFourier s (toTorus (Pi.single a t)) =
      Complex.exp (Complex.I * ((2 * Real.pi * t * (s a : ℝ) : ℝ) : ℂ)) := by
  rw [monomial_on_lift]
  congr 2
  unfold LeanDirac.latticePhase radians
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

theorem monomial_axisShift (s : CubicSite) (a : Fin 3) (t : ℝ) (x : Torus) :
    mFourier s (axisShift a t x) =
      mFourier s x * Complex.exp (Complex.I * ((2 * Real.pi * t * (s a : ℝ) : ℝ) : ℂ)) := by
  rw [axisShift, monomial_add_point, monomial_axis_lift]

/-- Continuous axis derivative under the translation group on the torus.
Continuity of both functions makes the integration argument uniform across
the edges of a fundamental domain. -/
structure AxisSmooth (a : Fin 3) (F : Spectrum) where
  /-- Continuous derivative of the spectrum along axis translations. -/
  slope : Spectrum
  along : ∀ x t, HasDerivAt (fun u => F (axisShift a u x)) (slope (axisShift a t x)) t

theorem synthesis_translated (a : Fin 3) (s : CubicSite) (F : Spectrum) (t : ℝ) :
    (∫ x : Torus, mFourier s x * F (axisShift a t x)) =
      Complex.exp (-(Complex.I * ((2 * Real.pi * t * (s a : ℝ) : ℝ) : ℂ))) *
        synthesis F s := by
  let u := toTorus (Pi.single a t)
  let beta := Complex.I * ((2 * Real.pi * t * (s a : ℝ) : ℝ) : ℂ)
  have hi := MeasureTheory.integral_add_right_eq_self
    (μ := volume) (fun x : Torus => mFourier s x * F x) u
  change (∫ x : Torus, mFourier s (axisShift a t x) * F (axisShift a t x)) =
    (∫ x : Torus, mFourier s x * F x) at hi
  have he : (fun x : Torus => mFourier s (axisShift a t x) * F (axisShift a t x)) =
    fun x => Complex.exp beta * (mFourier s x * F (axisShift a t x)) := by
      funext x
      rw [monomial_axisShift]
      change mFourier s x * Complex.exp beta * F (axisShift a t x) =
        Complex.exp beta * (mFourier s x * F (axisShift a t x))
      ring
  rw [he, integral_const_mul] at hi
  change _ = Complex.exp (-beta) * synthesis F s
  rw [synthesis_integral, ← hi, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    one_mul]

private theorem derivative_under_synthesis {a : Fin 3} {F : Spectrum}
    (S : AxisSmooth a F) (s : CubicSite) :
    HasDerivAt (fun t : ℝ => ∫ x : Torus, mFourier s x * F (axisShift a t x))
      (synthesis S.slope s) 0 := by
  have hm (t : ℝ) :
      Continuous (fun x : Torus => mFourier s x * F (axisShift a t x)) :=
    (mFourier s).continuous.mul (F.continuous.comp (continuous_axisShift a t))
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Torus)) (x₀ := (0 : ℝ)) (s := Set.univ)
    (F := fun (t : ℝ) (x : Torus) => mFourier s x * F (axisShift a t x))
    (F' := fun t x => mFourier s x * S.slope (axisShift a t x))
    (bound := fun _ => ‖S.slope‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    (continuous_integrable (hm 0))
    (((mFourier s).continuous.mul
      (S.slope.continuous.comp (continuous_axisShift a 0))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x t _ => by
      rw [norm_mul, monomial_norm, one_mul]
      exact S.slope.norm_coe_le_norm _)
    (integrable_const _)
    (Filter.Eventually.of_forall fun x t _ => (S.along x t).const_mul (mFourier s x))
  simpa only [axisShift_zero, synthesis_integral] using hh.2

theorem synthesis_axis_derivative {a : Fin 3} {F : Spectrum}
    (S : AxisSmooth a F) (s : CubicSite) :
    synthesis S.slope s =
      -(Complex.I * ((2 * Real.pi * (s a : ℝ) : ℝ) : ℂ)) * synthesis F s := by
  have hd := derivative_under_synthesis S s
  simp_rw [synthesis_translated] at hd
  let b : ℂ := -(Complex.I * ((2 * Real.pi * (s a : ℝ) : ℝ) : ℂ))
  have he : HasDerivAt (fun t : ℝ => Complex.exp (b * (t : ℂ)) * synthesis F s)
      (b * synthesis F s) 0 := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul b).cexp).mul_const
      (synthesis F s)
  apply hd.unique
  convert he using 1
  funext t
  congr 2
  unfold b
  push_cast
  ring

/-- Multiplication by the actual integer position is represented by
i times the torus derivative, divided by one turn in radians. -/
def positionSpectrum {a : Fin 3} {F : Spectrum} (S : AxisSmooth a F) : Spectrum :=
  (Complex.I / (2 * Real.pi : ℝ)) • S.slope

theorem synthesis_position {a : Fin 3} {F : Spectrum} (S : AxisSmooth a F) (s : CubicSite) :
    synthesis (positionSpectrum S) s = (s a : ℂ) * synthesis F s := by
  rw [positionSpectrum, synthesis_scale, synthesis_axis_derivative]
  have hp : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination -((s a : ℤ) : ℂ) * synthesis F s * Complex.I_sq

theorem synthesis_pair (F G : Spectrum) :
    HasSum (fun s : CubicSite => conj (synthesis F s) * synthesis G s)
      (∫ x : Torus, conj (F x) * G x) := by
  let fl := F.toLp 2 volume ℂ
  let gl := G.toLp 2 volume ℂ
  have hf : (fl : Torus → ℂ) =ᵐ[volume] F := F.coeFn_toAEEqFun _
  have hg : (gl : Torus → ℂ) =ᵐ[volume] G := G.coeFn_toAEEqFun _
  have hs := UnitAddTorus.hasSum_prod_mFourierCoeff fl gl
  have hi : (∫ x : Torus, conj (fl x) * gl x) = ∫ x : Torus, conj (F x) * G x := by
    apply integral_congr_ae
    filter_upwards [hf, hg] with x hfx hgx
    rw [hfx, hgx]
  rw [hi] at hs
  have hneg := (Equiv.neg CubicSite).hasSum_iff.mpr hs
  simpa only [fl, gl, Function.comp_def, UnitAddTorus.mFourierCoeff_toLp, synthesis_coeff,
    Equiv.neg_apply] using hneg

private theorem conj_self_re (z : ℂ) : (conj z * z).re = Complex.normSq z := by
  simp [Complex.mul_re, Complex.normSq_apply]

/-- Ordinary spatial intensity, directly from the lattice amplitudes. -/
def mass (f : ScalarField) : ℝ := ∑' s : CubicSite, Complex.normSq (f s)

theorem synthesis_mass_sum (F : Spectrum) :
    HasSum (fun s : CubicSite => Complex.normSq (synthesis F s))
      (∫ x : Torus, Complex.normSq (F x)) := by
  have h := Complex.hasSum_re (synthesis_pair F F)
  have he : (∫ x : Torus, (conj (F x) * F x).re) = (∫ x : Torus, conj (F x) * F x).re :=
    integral_re (continuous_integrable
      ((Complex.continuous_conj.comp F.continuous).mul F.continuous))
  rw [← he] at h
  simpa only [conj_self_re] using h

theorem synthesis_mass (F : Spectrum) :
    mass (synthesis F) = ∫ x : Torus, Complex.normSq (F x) :=
  (synthesis_mass_sum F).tsum_eq

/-- Actual first position moment on the infinite lattice. -/
def firstMoment (a : Fin 3) (f : ScalarField) : ℝ :=
  ∑' s : CubicSite, (s a : ℝ) * Complex.normSq (f s)

theorem synthesis_firstMoment_sum {a : Fin 3} {F : Spectrum} (S : AxisSmooth a F) :
    HasSum (fun s : CubicSite => (s a : ℝ) * Complex.normSq (synthesis F s))
      (∫ x : Torus, (conj (F x) * positionSpectrum S x).re) := by
  have h := Complex.hasSum_re (synthesis_pair F (positionSpectrum S))
  have he : (∫ x : Torus, (conj (F x) * positionSpectrum S x).re) =
      (∫ x : Torus, conj (F x) * positionSpectrum S x).re :=
    integral_re (continuous_integrable ((Complex.continuous_conj.comp F.continuous).mul
      (positionSpectrum S).continuous))
  rw [← he] at h
  convert h using 1
  funext s
  rw [synthesis_position]
  rw [show conj (synthesis F s) * ((s a : ℂ) * synthesis F s) =
    (s a : ℂ) * (conj (synthesis F s) * synthesis F s) by ring]
  rw [← Complex.ofReal_intCast, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, conj_self_re]

theorem synthesis_firstMoment {a : Fin 3} {F : Spectrum} (S : AxisSmooth a F) :
    firstMoment a (synthesis F) = ∫ x : Torus, (conj (F x) * positionSpectrum S x).re :=
  (synthesis_firstMoment_sum S).tsum_eq

/-- Weighted bond phase-current of the literal site field, calibrated with
the C19 second moment. -/
def localMomentum (a : Fin 3) (f : ScalarField) (s : CubicSite) : ℝ :=
  (∑ d : C19Neighbor, c19Weight d * (c19Coord a d : ℝ) *
    (conj (f s) * f (LeanDirac.infiniteC19Neighbor s d)).im) / 12

/-- Position as multiplication by the selected lattice coordinate. -/
def sitePosition (a : Fin 3) (f : ScalarField) (s : CubicSite) : ℂ :=
  (s a : ℂ) * f s

/-- The exact position-stencil commutator. This is the same operation used
by the C19 snapshot uncertainty proof. -/
theorem stencil_position_commutator (a : Fin 3) (f : ScalarField) (s : CubicSite) :
    sitePosition a (difference19 f) s - difference19 (sitePosition a f) s =
      ∑ d : C19Neighbor, (c19Weight d : ℂ) * (c19Coord a d : ℂ) *
        f (LeanDirac.infiniteC19Neighbor s d) := by
  unfold sitePosition difference19 Stage1Native.scalarC19Laplacian
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  change (s a : ℂ) * ((c19Weight d : ℂ) * (f s - f (LeanDirac.infiniteC19Neighbor s d))) -
    (c19Weight d : ℂ) * ((s a : ℂ) * f s -
      ((s a + c19Coord a d : ℤ) : ℂ) * f (LeanDirac.infiniteC19Neighbor s d)) = _
  push_cast
  ring

theorem localMomentum_commutator (a : Fin 3) (f : ScalarField) (s : CubicSite) :
    localMomentum a f s =
      (conj (f s) * (-Complex.I *
        (sitePosition a (difference19 f) s - difference19 (sitePosition a f) s) / 12)).re := by
  have h12 : (12 : ℂ) = (12 : ℝ) := by norm_num
  rw [stencil_position_commutator, h12, ← mul_div_assoc,
    show conj (f s) * (-Complex.I * ∑ d : C19Neighbor,
        (c19Weight d : ℂ) * (c19Coord a d : ℂ) * f (LeanDirac.infiniteC19Neighbor s d)) =
      -Complex.I * (conj (f s) * ∑ d : C19Neighbor,
        (c19Weight d : ℂ) * (c19Coord a d : ℂ) * f (LeanDirac.infiniteC19Neighbor s d)) by ring,
    Finset.mul_sum, Finset.mul_sum]
  have hh (z : ℂ) : (z / (12 : ℝ)).re = z.re / 12 := by
    rw [Complex.div_ofReal_re]
  rw [hh]
  unfold localMomentum
  apply congrArg (fun x : ℝ => x / 12)
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [show (c19Coord a d : ℂ) = ((c19Coord a d : ℝ) : ℂ) by push_cast; rfl]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- A diagonal Fourier observable computed from the same native bond. -/
def momentumSymbol (a : Fin 3) (x : Torus) : ℝ :=
  (∑ d : C19Neighbor, c19Weight d * (c19Coord a d : ℝ) * (bond d x).im) / 12

theorem continuous_momentumSymbol (a : Fin 3) : Continuous (momentumSymbol a) := by
  unfold momentumSymbol
  have hb (d : C19Neighbor) : Continuous (fun x : Torus =>
      c19Weight d * (c19Coord a d : ℝ) * (bond d x).im) :=
    continuous_const.mul (Complex.continuous_im.comp (bond d).continuous)
  exact (continuous_finsetSum Finset.univ fun d _ => hb d).div_const _

/-- Total momentum from phase correlations of neighboring physical sites. -/
def totalMomentum (a : Fin 3) (f : ScalarField) : ℝ :=
  ∑' s : CubicSite, localMomentum a f s

theorem synthesis_bond_pair (F : Spectrum) (d : C19Neighbor) :
    HasSum (fun s : CubicSite => (conj (synthesis F s) *
      synthesis F (LeanDirac.infiniteC19Neighbor s d)).im)
      (∫ x : Torus, Complex.normSq (F x) * (bond d x).im) := by
  have h := Complex.hasSum_im (synthesis_pair F (bond d * F))
  have he : (∫ x : Torus, (conj (F x) * (bond d * F) x).im) =
      (∫ x : Torus, conj (F x) * (bond d * F) x).im :=
    integral_im (continuous_integrable ((Complex.continuous_conj.comp
      F.continuous).mul (bond d * F).continuous))
  rw [← he] at h
  simp only [← synthesis_neighbor] at h
  convert h using 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change _ = (conj (F x) * (bond d x * F x)).im
  have hc : conj (F x) * F x = (Complex.normSq (F x) : ℂ) := by
    rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [show conj (F x) * (bond d x * F x) = (conj (F x) * F x) * bond d x by ring,
    hc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

theorem synthesis_momentum_sum (a : Fin 3) (F : Spectrum) :
    HasSum (fun s : CubicSite => localMomentum a (synthesis F) s)
      (∫ x : Torus, Complex.normSq (F x) * momentumSymbol a x) := by
  let w (d : C19Neighbor) : ℝ := c19Weight d * (c19Coord a d : ℝ)
  have hsum (S : Finset C19Neighbor) :
      HasSum (fun s : CubicSite => ∑ d ∈ S, w d * (conj (synthesis F s) *
        synthesis F (LeanDirac.infiniteC19Neighbor s d)).im)
        (∑ d ∈ S, w d * ∫ x : Torus, Complex.normSq (F x) * (bond d x).im) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert d S hd ih =>
      simp only [Finset.sum_insert hd]
      exact ((synthesis_bond_pair F d).mul_left (w d)).add ih
  have h := hsum Finset.univ
  have hd := h.div_const 12
  convert hd using 1
  · rfl
  · unfold momentumSymbol
    calc
      _ = ∫ x : Torus, ∑ d : C19Neighbor,
          w d * (Complex.normSq (F x) * (bond d x).im) / 12 := by
        congr 1
        funext x
        rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
        apply congrArg (fun z : ℝ => z / 12)
        apply Finset.sum_congr rfl
        intro d _
        unfold w
        ring
      _ = _ := by
        rw [integral_finsetSum]
        · simp_rw [integral_div, integral_const_mul, Finset.sum_div]
        · intro d _
          exact continuous_integrable ((continuous_const.mul
            ((Complex.continuous_normSq.comp F.continuous).mul
              (Complex.continuous_im.comp (bond d).continuous))).div_const _)

theorem synthesis_momentum (a : Fin 3) (F : Spectrum) :
    totalMomentum a (synthesis F) = ∫ x : Torus, Complex.normSq (F x) * momentumSymbol a x :=
  (synthesis_momentum_sum a F).tsum_eq

end

end Ehrenfest
