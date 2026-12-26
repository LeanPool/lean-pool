/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.DensityGradient.Gradient

/-!
# Bounds, obstruction, predictions

Obstruction: no single constant mass matches a varying profile
at two sites with different r (mass readout differs), local
rotation preserves det/trace so cannot flatten r, real rescaling
adds anti-symmetric (anti-Hermitian analogue) term unless constant.
Predictions: exact rational ramp numbers matching gate profiles.
-/

namespace LeanPool.DensityGradient

public section

/-- Obstruction: if r takes two different values, no constant c
equals r at both sites. -/
theorem no_constant_mass (r:Field)(i j:Nat)(h:r i ≠ r j) :
    ∀ c:Rat, ¬ (r i = c ∧ r j = c) := by
  intro c hc; exact h (hc.1.trans hc.2.symm)
/-- Stronger: constant-mass square differs from varying square
on a test spinor concentrated in component 1 at site i when
r(i+1)r(i) ≠ c^2 and psi2 = 0, D^2 psi1 = 0 hypotheses given. -/
theorem obstruction_square (r:Field)(psi:Spinor)(n:Nat)(c:Rat)
    (hpsi:psi.2 n = 0) (hD:D (D psi.1) n = 0) (hD2:D psi.2 n = 0)
    (h1:psi.1 n = 1) (hne:r n * r n ≠ c*c) :
    (H r (H r psi)).1 n ≠ c*c := by
  rw [H_sq_clean_fst, hpsi, hD, hD2, h1]; simp <;> grind
/-- Rotation obstruction: conjugation by any matrix with det 1
preserves det of mass term, so flattened mass c must satisfy
c^2 = r^2. -/
theorem rotation_preserves_mass_sq (u:Mat2)(r c:Rat)
    (hu:Mat2.det u = 1)
    (h:Mat2.mul (Mat2.mul u (Mat2.smul r Mat2.sigma3)) u
        = Mat2.smul c Mat2.sigma3) : c*c = r*r := by
  have hd := congrArg Mat2.det h
  simp [Mat2.det_mul, hu, Mat2.mass_det] at hd
  grind
/-- Rescaling obstruction (real analogue): rescaling factor f
with Df ≠ 0 adds nonzero term Df * psi; only constant f adds 0. -/
theorem rescaling_term (f psi:Field)(n:Nat) :
    D (mulOp f psi) n - f (n+1) * D psi n = D f n * psi n := by
  exact commutator f psi n
theorem rescaling_zero_iff (f:Field)(n:Nat)
    (h:∀ psi:Field, D f n * psi n = 0) : D f n = 0 := by
  have := h (constField 1); simpa [constField] using this
/-- Not total derivative, site form: gradient pairing depends on
where psi sits. Same r ramp, psi2 concentrated at site 0 vs
site 5 gives different pairings when Dr differs there. -/
theorem not_boundary_only :
    (gradTerm (fun k => if k=0 then 0 else 1)
      (constField 0, fun k => if k=0 then 1 else 0)).1 0 = -1
    ∧ (gradTerm (fun k => if k=0 then 0 else 1)
      (constField 0, fun k => if k=5 then 1 else 0)).1 0 = 0 := by
  constructor <;> simp [gradTerm, D, constField] <;> grind

/-- Lipschitz: sector A mass change bounded by coupling times
density change, exact equality form. -/
theorem sectorA_lipschitz (x y:Rat) :
    absRat (sectorA x - sectorA y) = (511/1000) * absRat (x - y) := by
  rw [show sectorA x - sectorA y = (511/1000)*(x-y) by
        simp [sectorA] <;> grind, absRat_mul,
      show absRat (511/1000 : Rat) = 511/1000 from
        absRat_of_nonneg (by grind)]
theorem sectorB_lipschitz (x y:Rat) :
    absRat (sectorB x - sectorB y) = (1/200000000) * absRat (x - y) := by
  rw [show sectorB x - sectorB y = (1/200000000)*(x-y) by
        simp [sectorB] <;> grind, absRat_mul,
      show absRat (1/200000000 : Rat) = 1/200000000 from
        absRat_of_nonneg (by grind)]
/-- Interval propagation: density in [lo,hi] puts sector A in
[511/1000 lo, 511/1000 hi] for lo ≤ hi. -/
theorem sectorA_interval {lo hi x:Rat} (h1:lo≤x)(h2:x≤hi) :
    (511/1000)*lo ≤ sectorA x ∧ sectorA x ≤ (511/1000)*hi := by
  constructor <;> simp [sectorA] <;> grind
/-- Gradient bound for sector A from density-gradient bound. -/
theorem sectorA_grad_bound (rho:Field)(psi:Spinor)(n:Nat)(B P:Rat)
    (hB:0≤B)(hP:0≤P)(h1:absRat (D rho n)≤B)(h2:absRat (psi.2 n)≤P) :
    absRat ((gradTerm (fun k => sectorA (rho k)) psi).1 n)
      ≤ (511/1000) * B * P := by
  have hD : absRat (D (fun k => sectorA (rho k)) n)
      ≤ (511/1000) * B := by
    have he : D (fun k => sectorA (rho k)) n
        = (511/1000) * D rho n := by simp [D, sectorA] <;> grind
    rw [he, absRat_mul,
      show absRat (511/1000 : Rat) = 511/1000 from
        absRat_of_nonneg (by grind)]
    exact Rat.mul_le_mul_of_nonneg_left h1 (by grind)
  have h := gradTerm_bound (fun k => sectorA (rho k)) psi n
    ((511/1000)*B) P (by grind) hP hD h2
  grind
/-- Predictions, exact rational gate analogues. -/
theorem pred_ramp_005 : (511/1000:Rat) + 1/20 = 561/1000 := by grind
theorem pred_grad_gentle : absRat ((1:Rat)/200) = 1/200 :=
  absRat_of_nonneg (by grind)
theorem pred_sectorA_double : sectorA 2 = 511/500 := by
  simp [sectorA] <;> grind
theorem pred_sectorA_half : sectorA (1/2) = 511/2000 := by
  simp [sectorA] <;> grind
theorem pred_gap_double_sq : sectorA 2 * sectorA 2 = 261121/250000 := by
  rw [pred_sectorA_double] <;> grind
/-- Critical-density switch weight 1/2 statement form: at equal
sector weights w = 1-w gives w = 1/2. -/
theorem switch_weight_half (w:Rat)(h:w = 1-w) : w = 1/2 := by grind
/-- Falsifiable prediction form: gradient component at a site
with Dr = 1/40 and psi2 = 1 is exactly -1/40, sign negative.
Measured sign opposite would kill this coupling sign. -/
theorem pred_sign (r:Field)(psi:Spinor)(n:Nat)
    (hr:D r n = 1/40)(hp:psi.2 n = 1) :
    (gradTerm r psi).1 n = -1/40 := by
  simp [gradTerm, hr, hp] <;> grind

end

end LeanPool.DensityGradient
