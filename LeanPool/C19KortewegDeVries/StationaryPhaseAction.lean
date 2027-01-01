/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.SlowCertificate
public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Native homogeneous phase action through cubic order -/

@[expose] public section

namespace C19KdV.ActionJet

open C19Bogoliubov C19Jeans C19Core.CoarseGraining Polynomial

noncomputable section

/-- Matter population on the occupied seed orbit. -/
def population : ℝ := occupation seed
/-- Regulator population on the occupied seed orbit. -/
def density : ℝ := seed
/-- First density derivative of the regulator well at the seed. -/
def slope : ℝ := wellSlope seed
/-- Second density derivative of the regulator well at the seed. -/
def curvature : ℝ := 60*(seed-19^2)^3/19^8
/-- Axis sound speed inferred from the acoustic root. -/
def velocity (s : ℝ) : ℝ := Real.sqrt (6*s)

/-- Matter time-phase inertia after the radial response is resolved. -/
def matterMass : ℝ := 2*population*effectiveInertia seed
/-- Regulator time-phase inertia on the same orbit. -/
def regulatorMass : ℝ := 2*density
/-- Off-diagonal axis stiffness from the reciprocal area bonds. -/
def crossGradient : ℝ := 24*population*density/361
/-- Regulator axis stiffness including the direct spring. -/
def regulatorGradient : ℝ := 24*density+crossGradient

theorem phase_hessian_determinant (s : ℝ) :
    (6*s*matterMass - crossGradient)*(6*s*regulatorMass - regulatorGradient) -
      crossGradient^2 = 144*population*density*acousticLimit seed s := by
  unfold matterMass regulatorMass regulatorGradient crossGradient acousticLimit
    mixingSquared matterStiffness regulatorStiffness population density gamma
  ring

/-- Regulator phase-gradient component with matter component one. -/
def direction (s : ℝ) : ℝ := crossGradient / (6*s*regulatorMass-regulatorGradient)

theorem direction_bounds {s : ℝ} (h : s ∈ slowBand) :
    -(1/4 : ℝ) < direction s ∧ direction s < -(1/8 : ℝ) := by
  change (64/1000 : ℝ) < s ∧ s < 65/1000 at h
  unfold direction
  have hneg : 6*s*regulatorMass-regulatorGradient < 0 := by
    norm_num [regulatorMass, regulatorGradient, crossGradient, population, density,
      seed, occupation, calibrationWell]
    linarith [h.2]
  constructor
  · apply (lt_div_iff_of_neg hneg).2
    norm_num [regulatorMass, regulatorGradient, crossGradient, population, density,
      seed, occupation, calibrationWell]
    linarith [h.2]
  · apply (div_lt_iff_of_neg hneg).2
    norm_num [regulatorMass, regulatorGradient, crossGradient, population, density,
      seed, occupation, calibrationWell]
    linarith [h.1]

/-- Derivative of the centered matter symbol at its carrier frequency. -/
def temporalFirst : ℝ := 2*(carrier seed).im/timeStep

/-- First regulator population response on the slow characteristic. -/
def regulatorResponse (s : ℝ) : ℝ :=
  velocity s * temporalFirst/(slope-1)

/-- Third stationary phase derivative divided by the regulator response. -/
def normalizedThird (s : ℝ) : ℝ :=
  population*timeStep^2*(slope-1)*(6*s) +
    6*(6*s)*((direction s)^2 - slope*carrierCos seed) -
    curvature*(regulatorResponse s)^2 - 72*(direction s)^2 -
    (72/361)*(population-density*slope)*(1+direction s)^2

theorem normalized_third_pos {s : ℝ} (hs : s ∈ slowBand) :
    0 < normalizedThird s := by
  have hy := direction_bounds hs
  have hyabs : |direction s| < 1/4 := abs_lt.mpr ⟨hy.1, by linarith [hy.2]⟩
  have hy₂ : direction s ^ 2 < (1/4:ℝ)^2 := by
    rw [← sq_abs (direction s)]
    exact pow_lt_pow_left₀ hyabs (abs_nonneg _) (by decide)
  have hypos : (3/4:ℝ) < 1 + direction s := by linarith [hy.1]
  have hyplus : (3/4:ℝ)^2 < (1 + direction s)^2 :=
    pow_lt_pow_left₀ hypos (by norm_num) (by decide)
  have hst : 0 < 6*s ∧ 6*s < 39/100 := by
    change (64/1000 : ℝ) < s ∧ s < 65/1000 at hs
    constructor <;> linarith [hs.1,hs.2]
  have hpop : 0 < population := by norm_num [population, occupation, calibrationWell, seed]
  have hslope : 1 < slope := seed_well_slope
  have hcurv : curvature < 0 := by norm_num [curvature, seed]
  have hcos : 0 < slope * carrierCos seed ∧ slope * carrierCos seed < 2 := by
    norm_num [slope, carrierCos, restRate, occupation, calibrationWell, timeStep, wellSlope, seed]
  have hgradient : 36 < -(72/361)*(population-density*slope) := by
    norm_num [density, population, slope, occupation, calibrationWell, wellSlope, seed]
  have ht₁ : 0 ≤ population*timeStep^2*(slope-1)*(6*s) :=
    mul_nonneg (mul_nonneg (mul_nonneg hpop.le (sq_nonneg _)) (sub_nonneg.mpr hslope.le)) hst.1.le
  have ht₂ : -(5:ℝ) < 6*(6*s)*((direction s)^2 - slope*carrierCos seed) := by
    have h := mul_lt_mul_of_pos_left hcos.2 hst.1
    nlinarith only [h, hst.2, mul_nonneg hst.1.le (sq_nonneg (direction s))]
  have ht₃ : 0 ≤ -curvature * (regulatorResponse s)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have ht₄ : (20:ℝ) < -(72/361)*(population-density*slope)*(1+direction s)^2 := by
    have h := mul_lt_mul_of_pos_right hgradient (by positivity : 0 < (1+direction s)^2)
    nlinarith only [h,hyplus]
  unfold normalizedThird
  linarith only [ht₁,ht₂,ht₃,ht₄,hy₂]

/-- Coefficients through cubic order, with no factorial convention for stored entries. -/
structure Jet3 where
  /-- The constant coefficient. -/
  z : ℝ
  /-- The linear coefficient. -/
  d : ℝ
  /-- The quadratic coefficient. -/
  q : ℝ
  /-- The cubic coefficient. -/
  c : ℝ

/-- Add truncated Taylor data coefficient by coefficient. -/
def Jet3.plus (A B : Jet3) : Jet3 := ⟨A.z+B.z,A.d+B.d,A.q+B.q,A.c+B.c⟩

/-- Multiply every Taylor coefficient by a real scalar. -/
def Jet3.scale (s : ℝ) (A : Jet3) : Jet3 := ⟨s*A.z,s*A.d,s*A.q,s*A.c⟩

/-- Multiply Taylor data and retain coefficients through order three. -/
def Jet3.mul (A B : Jet3) : Jet3 :=
  ⟨A.z*B.z,A.z*B.d+A.d*B.z,A.z*B.q+A.d*B.d+A.q*B.z,
    A.z*B.c+A.d*B.q+A.q*B.d+A.c*B.z⟩

/-- Represent the Taylor data by an ordinary cubic polynomial. -/
def Jet3.asPolynomial (A : Jet3) : ℝ[X] :=
  monomial 0 A.z + monomial 1 A.d + monomial 2 A.q + monomial 3 A.c

theorem jet_mul_third (A B : Jet3) :
    (A.asPolynomial*B.asPolynomial).coeff 3 = (A.mul B).c := by
  rw [coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun i j => A.asPolynomial.coeff i * B.asPolynomial.coeff j)]
  simp [Jet3.asPolynomial, Jet3.mul, Finset.sum_range_succ, coeff_monomial]

/-- Jet of the axis phase action after taking the exact centered kinetic symbol,
the V3.7 onsite energy, and both axis-gradient symbols. -/
def phaseActionJet (A B Kψ Kχ Lχ Larea W : Jet3) : Jet3 :=
  (A.mul Kψ).plus ((B.mul Kχ).plus
    (((A.mul A).scale (-(1/2))).plus (((A.mul B).scale (-1)).plus
    ((W.scale (-1)).plus (((B.mul Lχ).scale (-1)).plus
      (((A.mul B).mul Larea).scale (-(1/361))))))))

/-- Matter population data with the fixed first radial response. -/
def matterDensityJet (s a₂ a₃ : ℝ) : Jet3 :=
  ⟨population, -slope*regulatorResponse s, a₂, a₃⟩

/-- Regulator population data with the fixed first radial response. -/
def regulatorDensityJet (s b₂ b₃ : ℝ) : Jet3 :=
  ⟨density, regulatorResponse s, b₂, b₃⟩

/-- Centered matter time-symbol data about the occupied carrier. -/
def matterKineticJet (s : ℝ) : Jet3 :=
  ⟨population+density,-velocity s*temporalFirst,carrierCos seed*(velocity s)^2,
    timeStep^2*temporalFirst*(velocity s)^3/6⟩

/-- Centered regulator time-symbol data about its constant phase. -/
def regulatorKineticJet (s : ℝ) : Jet3 :=
  ⟨0,0,(velocity s * direction s)^2,0⟩

/-- Axis symbol of the direct regulator spring along the slow direction. -/
def springJet (s : ℝ) : Jet3 := ⟨0,0,12*(direction s)^2,0⟩

/-- Axis symbol of the product phase along the slow direction. -/
def areaJet (s : ℝ) : Jet3 := ⟨0,0,12*(1+direction s)^2,0⟩

/-- On-site regulator well evaluated on the regulator density data. -/
def restoringJet (s b₂ b₃ : ℝ) : Jet3 :=
  ⟨0,-population*regulatorResponse s,
    -population*b₂+slope*(regulatorResponse s)^2/2,
    -population*b₃+slope*regulatorResponse s*b₂+curvature*(regulatorResponse s)^3/6⟩

theorem stationary_density_linear (s : ℝ) :
    (slope-1)*regulatorResponse s = velocity s * temporalFirst := by
  unfold regulatorResponse
  have h : slope ≠ 1 := seed_well_slope.ne'
  field_simp [sub_ne_zero.mpr h]

/-- The cubic stationary jet is independent of all second and third density coefficients. -/
theorem cubic_stationary_jet {s : ℝ} (hs : 0 ≤ s) (a₂ a₃ b₂ b₃ : ℝ) :
    6 * (phaseActionJet (matterDensityJet s a₂ a₃) (regulatorDensityJet s b₂ b₃)
      (matterKineticJet s) (regulatorKineticJet s) (springJet s) (areaJet s)
      (restoringJet s b₂ b₃)).c = regulatorResponse s * normalizedThird s := by
  have hν : (velocity s)^2 = 6*s := Real.sq_sqrt (by positivity)
  have hρ := stationary_density_linear s
  unfold phaseActionJet Jet3.plus Jet3.scale Jet3.mul matterDensityJet regulatorDensityJet
    matterKineticJet regulatorKineticJet springJet areaJet restoringJet normalizedThird
  dsimp only
  linear_combination
    (6*a₂ - population*timeStep^2*(velocity s)^2)*hρ +
    (population*timeStep^2*(slope-1)*regulatorResponse s +
      6*regulatorResponse s*((direction s)^2-slope*carrierCos seed))*hν
/-- Twice the native homogeneous phase action density. The two kinetic
symbols use the temporal centered spacing. The force rates use independently
measured phase pitches for the spring and area channels. -/
def homogeneousPhaseAction (a b u v spring area : ℝ) : ℝ :=
  a*u + b*v - a^2/2 - a*b - (b-19^2)^6/(2*19^8) - b*spring - a*b*area/361

theorem homogeneous_action_matter (a b u v spring area : ℝ) :
    HasDerivAt (fun p => homogeneousPhaseAction p b u v spring area)
      (u - (polarizedRates a b 0 spring 0 area 0).psi) a := by
  have h := hasDerivAt_id a
  have H := (((h.mul_const u).add_const (b*v)).sub ((h.pow 2).div_const 2)).sub (h.mul_const b)
  have H := (((H.sub_const ((b-19^2)^6/(2*19^8))).sub_const (b*spring)).sub
    (((h.mul_const b).mul_const area).div_const 361))
  convert H using 1
  · rfl
  · unfold polarizedRates
    dsimp only [id]
    ring

theorem homogeneous_action_regulator (a b u v spring area : ℝ) :
    HasDerivAt (fun p => homogeneousPhaseAction a p u v spring area)
      (v - (polarizedRates a b 0 spring 0 area 0).probe) b := by
  have h := hasDerivAt_id b
  have H := (((h.mul_const v).const_add (a*u)).sub_const (a^2/2)).sub (h.const_mul a)
  have H := (((H.sub (((h.sub_const (19^2)).pow 6).div_const (2*19^8))).sub
    (h.mul_const spring)).sub (((h.const_mul a).mul_const area).div_const 361))
  convert H using 1
  · rfl
  · unfold polarizedRates calibrationWell
    dsimp only [id]
    ring

theorem restoring_well_split (b y : ℝ) :
    let a := b-19^2
    (b+y-19^2)^6/(2*19^8) =
      (b-19^2)^6/(2*19^8) + calibrationWell b*y + wellSlope b*y^2/2 +
      (60*a^3/19^8)*y^3/6 + y^4*(15*a^2+6*a*y+y^2)/(2*19^8) := by
  unfold calibrationWell wellSlope
  dsimp only
  ring

theorem matter_mass_from_stationary_curvature :
    matterMass = 2*population*carrierCos seed + temporalFirst^2*slope/(slope-1) := by
  have h : slope-1 ≠ 0 := sub_ne_zero.mpr seed_well_slope.ne'
  have ha : population ≠ 0 := (occupation_pos seed_background.belowVacuum).ne'
  have hb : density ≠ 0 := seed_background.positive.ne'
  have ht := time_pos.ne'
  have hv := carrier_im_sq seed_background
  unfold matterMass effectiveInertia timeFactor temporalFirst
  rw [div_pow, mul_pow (2:ℝ), hv, radial_rest_identity]
  change 2*population*(carrierCos seed + carrierSinSq seed*(4/timeStep^2)*
    (2*density*slope)/(4*population*density*(slope-1))) =
    2*population*carrierCos seed + (2:ℝ)^2*carrierSinSq seed/timeStep^2*slope/(slope-1)
  field_simp [h, ha, hb, ht]

theorem regulator_response_pos {s : ℝ} (hs : 0 < s) : 0 < regulatorResponse s := by
  have hsin : 0 < (carrier seed).im := by
    have hh : 0 < ((carrier seed).im)^2 := by
      rw [carrier_im_sq seed_background]
      exact seed_carrier_sine_positive
    have hh' : 0 ≤ (carrier seed).im := by
      change 0 ≤ timeStep * Real.sqrt (centeredPhaseRateSq timeStep (restRate seed))
      positivity [time_pos]
    by_contra! hbad
    have hz := le_antisymm hbad hh'
    rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
    exact (lt_irrefl _ hh)
  have hr : 0 < temporalFirst := by unfold temporalFirst; positivity [time_pos]
  have hv : 0 < velocity s := Real.sqrt_pos.mpr (by positivity)
  unfold regulatorResponse
  exact div_pos (mul_pos hv hr) (sub_pos.mpr seed_well_slope)

theorem slow_stationary_jet_positive {s : ℝ} (hs : s ∈ slowBand) (a₂ a₃ b₂ b₃ : ℝ) :
    0 < (phaseActionJet (matterDensityJet s a₂ a₃) (regulatorDensityJet s b₂ b₃)
      (matterKineticJet s) (regulatorKineticJet s) (springJet s) (areaJet s)
      (restoringJet s b₂ b₃)).c := by
  have hp : 0 < s := lt_trans (by norm_num : (0 : ℝ) < 64/1000) hs.1
  have h := cubic_stationary_jet hp.le a₂ a₃ b₂ b₃
  have hpos := mul_pos (regulator_response_pos hp) (normalized_third_pos hs)
  linarith
/-- Cubic Taylor polynomial of the centered phase symbol about a carrier phase. -/
theorem centered_phase_jet (g θ c x : ℝ) :
    taylorWithinEval (fun t => g*(1-Real.cos (θ+c*t))) 3 Set.univ 0 x =
      g*(1-Real.cos θ) + (g*Real.sin θ*c)*x +
      (g*Real.cos θ*c^2/2)*x^2 - (g*Real.sin θ*c^3/6)*x^3 := by
  let f : ℝ → ℝ := fun t => g*(1-Real.cos (θ+c*t))
  let u : ℝ → ℝ := fun t => θ+c*t
  have hu (t : ℝ) : HasDerivAt u c t := by
    simpa [u] using ((hasDerivAt_id t).const_mul c).const_add θ
  have h1 : deriv f = fun t => g*c*Real.sin (u t) := by
    funext t
    have h := ((Real.hasDerivAt_cos (u t)).comp t (hu t)).const_sub 1
    convert (h.const_mul g).deriv using 1
    · rfl
    · ring
  have h2 : iteratedDeriv 2 f = fun t => g*c^2*Real.cos (u t) := by
    rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, h1]
    funext t
    have h := ((Real.hasDerivAt_sin (u t)).comp t (hu t)).const_mul (g*c)
    convert h.deriv using 1
    · simp only [Function.comp_apply]
    · ring
  have h3 : iteratedDeriv 3 f = fun t => -(g*c^3*Real.sin (u t)) := by
    rw [show (3:ℕ) = 2+1 by decide, iteratedDeriv_succ, h2]
    funext t
    have h := ((Real.hasDerivAt_cos (u t)).comp t (hu t)).const_mul (g*c^2)
    convert h.deriv using 1
    · simp only [Function.comp_apply]
    · ring
  change taylorWithinEval f 3 Set.univ 0 x = _
  simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, Finset.sum_range_succ,
    h1, h2, h3, Nat.factorial, smul_eq_mul]
  simp [f, u]
  ring

theorem slow_phase_direction_is_kernel {s : ℝ}
    (h : IsolatedSlope (64 / 1000) (65 / 1000) s) :
    (6*s*matterMass-crossGradient)-crossGradient*direction s = 0 ∧
    -crossGradient+(6*s*regulatorMass-regulatorGradient)*direction s = 0 := by
  have hs := h.interior
  have hneg : 6*s*regulatorMass-regulatorGradient < 0 := by
    norm_num [regulatorMass, regulatorGradient, crossGradient, population, density,
      seed, occupation, calibrationWell]
    linarith [hs.2]
  have hd := phase_hessian_determinant s
  rw [h.root, mul_zero] at hd
  unfold direction
  constructor
  · rw [sub_eq_zero, ← mul_div_assoc]
    apply (eq_div_iff hneg.ne).2
    simpa only [pow_two] using sub_eq_zero.mp hd
  · rw [mul_comm (6*s*regulatorMass-regulatorGradient), div_mul_cancel₀ _ hneg.ne,
      neg_add_cancel]
/-- On the exact occupied carrier phase the time-symbol Taylor jet has
the coefficient used by the native stationary phase action. -/
theorem matter_time_taylor {θ : ℝ} (hc : Real.cos θ = carrierCos seed)
    (hi : Real.sin θ = (carrier seed).im) (s x : ℝ) :
    taylorWithinEval
      (fun t => (2/timeStep^2)*(1-Real.cos (θ+(-timeStep*velocity s)*t))) 3 Set.univ 0 x =
      ((matterKineticJet s).asPolynomial).eval x := by
  rw [centered_phase_jet, hc, hi]
  have ht := time_pos.ne'
  unfold matterKineticJet Jet3.asPolynomial temporalFirst carrierCos restRate population density
  simp only [eval_add, eval_monomial]
  field_simp [ht]
  ring

theorem regulator_time_taylor (s x : ℝ) :
    taylorWithinEval
      (fun t => (2/timeStep^2)*(1-Real.cos (0+(-timeStep*velocity s*direction s)*t)))
      3 Set.univ 0 x = ((regulatorKineticJet s).asPolynomial).eval x := by
  rw [centered_phase_jet]
  have ht := time_pos.ne'
  simp only [Real.cos_zero, Real.sin_zero, regulatorKineticJet, Jet3.asPolynomial,
    eval_add, eval_monomial]
  field_simp [ht]
  ring

theorem neighbor_symbol_taylor (q x : ℝ) :
    taylorWithinEval (fun t => axisStencilRate (q*t)) 3 Set.univ 0 x = 12*q^2*x^2 := by
  have he : (fun t => axisStencilRate (q*t)) =
      (fun t => 24*(1-Real.cos (0+q*t))) := by
    funext t
    rw [zero_add, axisStencilRate]
  rw [he]
  rw [centered_phase_jet, Real.cos_zero, Real.sin_zero]
  ring
/-- The occupied matter orbit supplies the phase used in its own kinetic jet. -/
theorem occupied_matter_time_taylor (s x : ℝ) :
    taylorWithinEval (fun t => (2/timeStep^2) *
      (1-Real.cos (Complex.arg (carrier seed)+(-timeStep*velocity s)*t))) 3 Set.univ 0 x =
      ((matterKineticJet s).asPolynomial).eval x := by
  have h := carrier_unit seed_background
  rw [Complex.normSq_eq_norm_sq] at h
  have hn : ‖carrier seed‖ = 1 := by
    have he := congrArg Real.sqrt h
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using he
  have hne : carrier seed ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hn
    norm_num at hn
  have hc : Real.cos (Complex.arg (carrier seed)) = carrierCos seed := by
    rw [Complex.cos_arg hne, hn, div_one, carrier_re]
  have hi : Real.sin (Complex.arg (carrier seed)) = (carrier seed).im := by
    rw [Complex.sin_arg, hn, div_one]
  exact matter_time_taylor hc hi s x
end

end C19KdV.ActionJet
