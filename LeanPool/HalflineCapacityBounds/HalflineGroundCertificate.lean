/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.RealDeriv

/-!
Concrete N=1 Dirichlet odd-Gaussian certificate for the DRE9 half-line resource forms.
The measure is actual Lebesgue volume restricted to (0,∞).  This module establishes
finite analytic data for one state; it asserts no spectral completeness, global
optimality, form-domain closure, Fourier bridge, or many-fermion conclusion.
-/

@[expose] public section

noncomputable section
open Real MeasureTheory Set

namespace CXS6105f.HalflineGround

/-- The normalization coefficient of the half-line Dirichlet oscillator ground orbital. -/
def coeff : ℝ := 2 * Real.pi ^ (-(1 / 4 : ℝ))
/-- The real Dirichlet oscillator ground orbital on the positive half-line. -/
def psi (u : ℝ) : ℝ := coeff * u * Real.exp (-u ^ 2 / 2)
/-- The explicit first derivative of the real ground orbital. -/
def dpsi (u : ℝ) : ℝ := coeff * (1 - u ^ 2) * Real.exp (-u ^ 2 / 2)
/-- The explicit second derivative of the real ground orbital. -/
def ddpsi (u : ℝ) : ℝ := coeff * (u ^ 3 - 3 * u) * Real.exp (-u ^ 2 / 2)
/-- Lebesgue measure restricted to the open positive half-line. -/
def halfline : Measure ℝ := volume.restrict (Ioi 0)

theorem coeff_sq_sqrt_pi : coeff ^ 2 * Real.sqrt Real.pi = 4 := by
  have hr : (Real.pi ^ (-(1 / 4 : ℝ))) ^ 2 = Real.pi ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  rw [coeff, mul_pow, hr, Real.sqrt_eq_rpow]
  calc
    (2 : ℝ) ^ 2 * Real.pi ^ (-(1 / 2 : ℝ)) * Real.pi ^ (1 / 2 : ℝ) =
        4 * (Real.pi ^ (-(1 / 2 : ℝ)) * Real.pi ^ (1 / 2 : ℝ)) := by ring
    _ = 4 := by rw [← Real.rpow_add Real.pi_pos]; norm_num

theorem gaussian_moment_integrable (n : ℕ) :
    Integrable (fun u : ℝ => u ^ n * Real.exp (-u ^ 2)) halfline := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ))
      (s := (n : ℝ)) (by norm_num) (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)
  simpa [halfline, IntegrableOn, Real.rpow_natCast] using h

theorem gaussian_moment_zero :
    (∫ u : ℝ, Real.exp (-u ^ 2) ∂halfline) = Real.sqrt Real.pi / 2 := by
  simpa [halfline] using integral_gaussian_Ioi (1 : ℝ)

theorem gaussian_moment_two :
    (∫ u : ℝ, u ^ 2 * Real.exp (-u ^ 2) ∂halfline) = Real.sqrt Real.pi / 4 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := (2 : ℝ)) (q := (2 : ℝ))
    (by norm_num) (by norm_num)
  have hg := Real.Gamma_nat_add_one_add_half 0
  norm_num at hg
  norm_num [halfline, Real.rpow_two] at h
  rw [hg] at h
  change (∫ u : ℝ in Ioi 0, u ^ 2 * Real.exp (-u ^ 2)) = _
  convert h using 1; ring

theorem gaussian_moment_four :
    (∫ u : ℝ, u ^ 4 * Real.exp (-u ^ 2) ∂halfline) = 3 * Real.sqrt Real.pi / 8 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := (2 : ℝ)) (q := (4 : ℝ))
    (by norm_num) (by norm_num)
  have hg := Real.Gamma_nat_add_one_add_half 1
  norm_num [Nat.doubleFactorial] at hg
  simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_two] at h
  norm_num at h
  rw [hg] at h
  change (∫ u : ℝ in Ioi 0, u ^ 4 * Real.exp (-u ^ 2)) = _
  convert h using 1; ring

theorem psi_zero : psi 0 = 0 := by simp [psi]

theorem hasDerivAt_psi (u : ℝ) : HasDerivAt psi (dpsi u) u := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2))
      (Real.exp (-u ^ 2 / 2) * (-u)) u := by
    have hx : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-u) u := by
      convert (((hasDerivAt_id u).pow 2).neg.div_const 2) using 1 <;> dsimp; ring
    exact hx.exp
  convert ((hasDerivAt_id u).const_mul coeff).mul he using 1
  · ext x; rfl
  · dsimp [dpsi]; ring

theorem hasDerivAt_dpsi (u : ℝ) : HasDerivAt dpsi (ddpsi u) u := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2))
      (Real.exp (-u ^ 2 / 2) * (-u)) u := by
    have hx : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-u) u := by
      convert (((hasDerivAt_id u).pow 2).neg.div_const 2) using 1 <;> dsimp; ring
    exact hx.exp
  convert (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).pow 2)).const_mul
    coeff).mul he using 1
  · ext x; rfl
  · dsimp [ddpsi]; ring

theorem deriv_psi (u : ℝ) : deriv psi u = dpsi u := (hasDerivAt_psi u).deriv
theorem deriv_dpsi (u : ℝ) : deriv dpsi u = ddpsi u := (hasDerivAt_dpsi u).deriv

theorem oscillator_ode (u : ℝ) : -deriv (deriv psi) u + u ^ 2 * psi u = 3 * psi u := by
  have hd : deriv psi = dpsi := funext deriv_psi
  rw [hd, deriv_dpsi]
  dsimp [psi, ddpsi]
  ring

theorem exp_half_square (u : ℝ) : Real.exp (-u ^ 2 / 2) ^ 2 = Real.exp (-u ^ 2) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem psi_square (u : ℝ) : psi u ^ 2 = coeff ^ 2 * (u ^ 2 * Real.exp (-u ^ 2)) := by
  rw [psi, mul_pow, mul_pow, exp_half_square]
  ring

theorem energy_density (u : ℝ) : u ^ 2 * psi u ^ 2 =
    coeff ^ 2 * (u ^ 4 * Real.exp (-u ^ 2)) := by
  rw [psi_square]
  ring

theorem derivative_density (u : ℝ) : dpsi u ^ 2 = coeff ^ 2 *
    (Real.exp (-u ^ 2) - 2 * (u ^ 2 * Real.exp (-u ^ 2)) +
      u ^ 4 * Real.exp (-u ^ 2)) := by
  rw [dpsi, mul_pow, mul_pow, exp_half_square]
  ring

theorem psi_sq_integrable : Integrable (fun u => psi u ^ 2) halfline := by
  simpa only [psi_square] using (gaussian_moment_integrable 2).const_mul (coeff ^ 2)

theorem energy_integrable : Integrable (fun u => u ^ 2 * psi u ^ 2) halfline := by
  simpa only [energy_density] using (gaussian_moment_integrable 4).const_mul (coeff ^ 2)

theorem dpsi_sq_integrable : Integrable (fun u => dpsi u ^ 2) halfline := by
  have h0 : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) halfline := by
    simpa using gaussian_moment_integrable 0
  simpa only [derivative_density, Pi.add_apply, Pi.sub_apply] using
    ((h0.sub ((gaussian_moment_integrable 2).const_mul 2)).add
      (gaussian_moment_integrable 4)).const_mul (coeff ^ 2)

theorem memLp_psi : MemLp psi 2 halfline := by
  apply (memLp_two_iff_integrable_sq ?_).2 psi_sq_integrable
  exact (show Continuous psi by unfold psi; fun_prop).aestronglyMeasurable

theorem memLp_dpsi : MemLp dpsi 2 halfline := by
  apply (memLp_two_iff_integrable_sq ?_).2 dpsi_sq_integrable
  exact (show Continuous dpsi by unfold dpsi; fun_prop).aestronglyMeasurable

theorem memLp_u_psi : MemLp (fun u => u * psi u) 2 halfline := by
  apply (memLp_two_iff_integrable_sq ?_).2
  · simpa [mul_pow] using energy_integrable
  · exact (show Continuous (fun u => u * psi u) by unfold psi; fun_prop).aestronglyMeasurable

theorem normalized : (∫ u : ℝ, psi u ^ 2 ∂halfline) = 1 := by
  simp_rw [psi_square]
  rw [integral_const_mul, gaussian_moment_two]
  nlinarith [coeff_sq_sqrt_pi]

theorem energy : (∫ u : ℝ, u ^ 2 * psi u ^ 2 ∂halfline) = 3 / 2 := by
  simp_rw [energy_density]
  rw [integral_const_mul, gaussian_moment_four]
  nlinarith [coeff_sq_sqrt_pi]

theorem derivative_resource : (∫ u : ℝ, (deriv psi u) ^ 2 ∂halfline) = 3 / 2 := by
  simp_rw [deriv_psi, derivative_density]
  have h0 : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) halfline := by
    simpa using gaussian_moment_integrable 0
  have hs :
      Integrable (fun u : ℝ =>
        Real.exp (-u ^ 2) - 2 * (u ^ 2 * Real.exp (-u ^ 2))) halfline :=
    h0.sub ((gaussian_moment_integrable 2).const_mul 2)
  rw [integral_const_mul, integral_add hs
    (gaussian_moment_integrable 4), integral_sub h0 ((gaussian_moment_integrable 2).const_mul 2),
    integral_const_mul, gaussian_moment_zero, gaussian_moment_two, gaussian_moment_four]
  nlinarith [coeff_sq_sqrt_pi]

theorem resource_product :
    (∫ u : ℝ, u ^ 2 * psi u ^ 2 ∂halfline) *
    (∫ u : ℝ, (deriv psi u) ^ 2 ∂halfline) = 9 / 4 := by
  rw [energy, derivative_resource]
  norm_num

/-- The source scaling u ↦ √a u, with the L² normalization factor a^(1/4). -/
def psiA (a u : ℝ) : ℝ := Real.sqrt (Real.sqrt a) * psi (Real.sqrt a * u)
/-- The first derivative in the orbital coordinate after dilation by the square root of a. -/
def dpsiA (a u : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt a) * Real.sqrt a * dpsi (Real.sqrt a * u)

theorem psiA_zero (a : ℝ) : psiA a 0 = 0 := by simp [psiA, psi_zero]

theorem hasDerivAt_psiA (a u : ℝ) : HasDerivAt (psiA a) (dpsiA a u) u := by
  convert ((hasDerivAt_psi (Real.sqrt a * u)).comp u
    ((hasDerivAt_id u).const_mul (Real.sqrt a))).const_mul
      (Real.sqrt (Real.sqrt a)) using 1
  · ext x; rfl
  · dsimp [dpsiA]; ring

theorem deriv_psiA (a u : ℝ) : deriv (psiA a) u = dpsiA a u :=
  (hasDerivAt_psiA a u).deriv

theorem psiA_square (a u : ℝ) : psiA a u ^ 2 =
    Real.sqrt a * (psi (Real.sqrt a * u) ^ 2) := by
  rw [psiA, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg a)]

theorem energyA_density {a : ℝ} (ha : 0 < a) (u : ℝ) :
    u ^ 2 * psiA a u ^ 2 = (Real.sqrt a)⁻¹ *
      ((Real.sqrt a * u) ^ 2 * psi (Real.sqrt a * u) ^ 2) := by
  rw [psiA_square]
  have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp

theorem derivativeA_density (a u : ℝ) : dpsiA a u ^ 2 =
    (Real.sqrt a * a) * dpsi (Real.sqrt a * u) ^ 2 := by
  rw [dpsiA, mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg a)]
  by_cases ha : 0 ≤ a
  · rw [Real.sq_sqrt ha]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ha)]
    simp

theorem integrable_dilate {f : ℝ → ℝ} (hf : Integrable f halfline)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun u => f (Real.sqrt a * u)) halfline := by
  have h := (integrableOn_Ioi_comp_mul_left_iff f 0 (Real.sqrt_pos.mpr ha)).2
    (by simpa [IntegrableOn, halfline] using hf)
  simpa [IntegrableOn, halfline] using h

theorem psiA_sq_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun u => psiA a u ^ 2) halfline := by
  simpa only [psiA_square] using (integrable_dilate psi_sq_integrable ha).const_mul (Real.sqrt a)

theorem energyA_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun u => u ^ 2 * psiA a u ^ 2) halfline := by
  simpa only [energyA_density ha] using
    (integrable_dilate energy_integrable ha).const_mul (Real.sqrt a)⁻¹

theorem dpsiA_sq_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun u => dpsiA a u ^ 2) halfline := by
  simpa only [derivativeA_density] using
    (integrable_dilate dpsi_sq_integrable ha).const_mul (Real.sqrt a * a)

theorem memLp_psiA {a : ℝ} (ha : 0 < a) : MemLp (psiA a) 2 halfline := by
  apply (memLp_two_iff_integrable_sq ?_).2 (psiA_sq_integrable ha)
  exact (show Continuous (psiA a) by unfold psiA psi; fun_prop).aestronglyMeasurable

theorem memLp_dpsiA {a : ℝ} (ha : 0 < a) : MemLp (dpsiA a) 2 halfline := by
  apply (memLp_two_iff_integrable_sq ?_).2 (dpsiA_sq_integrable ha)
  exact (show Continuous (dpsiA a) by unfold dpsiA dpsi; fun_prop).aestronglyMeasurable

theorem memLp_u_psiA {a : ℝ} (ha : 0 < a) :
    MemLp (fun u => u * psiA a u) 2 halfline := by
  apply (memLp_two_iff_integrable_sq ?_).2
  · simpa [mul_pow] using energyA_integrable ha
  · exact
      (show Continuous (fun u => u * psiA a u) by
        unfold psiA psi
        fun_prop).aestronglyMeasurable

theorem integral_dilate (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, f (Real.sqrt a * u) ∂halfline) =
      (Real.sqrt a)⁻¹ * (∫ u : ℝ, f u ∂halfline) := by
  simpa [halfline, smul_eq_mul] using integral_comp_mul_left_Ioi f 0 (Real.sqrt_pos.mpr ha)

theorem normalizedA {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, psiA a u ^ 2 ∂halfline) = 1 := by
  simp_rw [psiA_square]
  rw [integral_const_mul, integral_dilate (fun u => psi u ^ 2) ha, normalized]
  simp [(Real.sqrt_pos.mpr ha).ne']

theorem energyA {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, u ^ 2 * psiA a u ^ 2 ∂halfline) = 3 / (2 * a) := by
  simp_rw [energyA_density ha]
  rw [integral_const_mul, integral_dilate (fun u => u ^ 2 * psi u ^ 2) ha, energy]
  have hs := Real.sq_sqrt ha.le
  have hsne := (Real.sqrt_pos.mpr ha).ne'
  field_simp
  nlinarith [hs]

theorem derivative_resourceA {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, (deriv (psiA a) u) ^ 2 ∂halfline) = 3 * a / 2 := by
  simp_rw [deriv_psiA, derivativeA_density]
  rw [integral_const_mul, integral_dilate (fun u => dpsi u ^ 2) ha]
  have hq : (∫ u : ℝ, dpsi u ^ 2 ∂halfline) = 3 / 2 := by
    simpa only [deriv_psi] using derivative_resource
  rw [hq]
  have hsne := (Real.sqrt_pos.mpr ha).ne'
  field_simp

theorem resource_productA {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, u ^ 2 * psiA a u ^ 2 ∂halfline) *
    (∫ u : ℝ, (deriv (psiA a) u) ^ 2 ∂halfline) = 9 / 4 := by
  rw [energyA ha, derivative_resourceA ha]
  field_simp
  ring

/-- The dilation is exactly the usual odd-Gaussian source formula. -/
theorem psiA_formula {a : ℝ} (ha : 0 < a) (u : ℝ) :
    psiA a u = coeff * a ^ (3 / 4 : ℝ) * u * Real.exp (-a * u ^ 2 / 2) := by
  have hscale : Real.sqrt (Real.sqrt a) * Real.sqrt a = a ^ (3 / 4 : ℝ) := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul ha.le, ← Real.rpow_add ha]
    norm_num
  have hexp : -(Real.sqrt a * u) ^ 2 / 2 = -a * u ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt ha.le]
    ring
  dsimp [psiA, psi]
  rw [hexp]
  calc
    _ = coeff * (Real.sqrt (Real.sqrt a) * Real.sqrt a) * u *
        Real.exp (-a * u ^ 2 / 2) := by ring
    _ = _ := by rw [hscale]

/-- Actual analytic sufficiency witness for the source's N=1 resource threshold.
It proves no necessity statement or global optimization theorem. -/
theorem one_particle_budget_witness {E₀ Q₀ : ℝ} (hE : 0 < E₀)
    (hbudget : (9 : ℝ) / 4 ≤ E₀ * Q₀) :
    ∃ a : ℝ, 0 < a ∧
      (∫ u : ℝ, psiA a u ^ 2 ∂halfline) = 1 ∧
      (∫ u : ℝ, u ^ 2 * psiA a u ^ 2 ∂halfline) = E₀ ∧
      (∫ u : ℝ, (deriv (psiA a) u) ^ 2 ∂halfline) ≤ Q₀ := by
  let a : ℝ := 3 / (2 * E₀)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a, ha, normalizedA ha, ?_, ?_⟩
  · rw [energyA ha]
    dsimp [a]
    field_simp
  · rw [derivative_resourceA ha]
    have heq : 3 * a / 2 = 9 / (4 * E₀) := by dsimp [a]; ring
    rw [heq]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * E₀)).2
    nlinarith [hbudget]

/-- Canonical complex-valued orbital for the source's complex L² half-line. -/
def psiComplex (a u : ℝ) : ℂ := (psiA a u : ℂ)

theorem psiComplex_zero (a : ℝ) : psiComplex a 0 = 0 := by simp [psiComplex, psiA_zero]

theorem memLp_psiComplex {a : ℝ} (ha : 0 < a) :
    MemLp (psiComplex a) 2 halfline := (memLp_psiA ha).ofReal

theorem hasDerivAt_psiComplex (a u : ℝ) :
    HasDerivAt (psiComplex a) (dpsiA a u : ℂ) u :=
  (hasDerivAt_psiA a u).ofReal_comp

theorem complex_norm_square (a u : ℝ) :
    ‖psiComplex a u‖ ^ 2 = psiA a u ^ 2 := by simp [psiComplex, Complex.norm_real]

theorem complex_deriv_norm_square (a u : ℝ) :
    ‖deriv (psiComplex a) u‖ ^ 2 = dpsiA a u ^ 2 := by
  rw [(hasDerivAt_psiComplex a u).deriv]
  simp [Complex.norm_real]

theorem memLp_deriv_psiComplex {a : ℝ} (ha : 0 < a) :
    MemLp (deriv (psiComplex a)) 2 halfline := by
  have heq : deriv (psiComplex a) = fun u => (dpsiA a u : ℂ) :=
    funext (fun u => (hasDerivAt_psiComplex a u).deriv)
  rw [heq]
  exact (memLp_dpsiA ha).ofReal

theorem normalizedComplex {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, ‖psiComplex a u‖ ^ 2 ∂halfline) = 1 := by
  simpa only [complex_norm_square] using normalizedA ha

theorem energyComplex {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, u ^ 2 * ‖psiComplex a u‖ ^ 2 ∂halfline) = 3 / (2 * a) := by
  simpa only [complex_norm_square] using energyA ha

theorem derivative_resourceComplex {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, ‖deriv (psiComplex a) u‖ ^ 2 ∂halfline) = 3 * a / 2 := by
  simp_rw [complex_deriv_norm_square]
  simpa only [deriv_psiA] using derivative_resourceA ha

/-- Joined finite analytic certificate, including the actual complex derivative.
The source's Sobolev/closed-form and Fourier operator correspondences are separate. -/
theorem analytic_certificateA {a : ℝ} (ha : 0 < a) :
    psiComplex a 0 = 0 ∧
    MemLp (psiComplex a) 2 halfline ∧
    MemLp (deriv (psiComplex a)) 2 halfline ∧
    MemLp (fun u => u * psiA a u) 2 halfline ∧
    Integrable (fun u => psiA a u ^ 2) halfline ∧
    Integrable (fun u => u ^ 2 * psiA a u ^ 2) halfline ∧
    Integrable (fun u => dpsiA a u ^ 2) halfline ∧
    (∫ u : ℝ, ‖psiComplex a u‖ ^ 2 ∂halfline) = 1 ∧
    (∫ u : ℝ, u ^ 2 * ‖psiComplex a u‖ ^ 2 ∂halfline) = 3 / (2 * a) ∧
    (∫ u : ℝ, ‖deriv (psiComplex a) u‖ ^ 2 ∂halfline) = 3 * a / 2 :=
  ⟨psiComplex_zero a, memLp_psiComplex ha, memLp_deriv_psiComplex ha,
    memLp_u_psiA ha, psiA_sq_integrable ha, energyA_integrable ha,
    dpsiA_sq_integrable ha, normalizedComplex ha, energyComplex ha,
    derivative_resourceComplex ha⟩



end CXS6105f.HalflineGround
