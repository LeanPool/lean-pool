/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.DensityGradient.Action
public import LeanPool.DensityGradient.Basic

/-!
# Gradient term: operator square, absence, scaling, bounds

Spinor field: pair of fields. Hamiltonian
`H = gamma D + sigma3 r` in real representation:
`(H psi)_1 = D psi_2 + r psi_1`, `(H psi)_2 = -D psi_1 - r psi_2`
with `D` forward difference and `r` multiplication by profile.
Exact operator identity proved sitewise:
`H^2 = -D^2 + r_shifted^2 - sigma1 (Dr)` in the precise shifted
form below (forward difference shifts are stated, not hidden).
Constant profile: gradient term identically zero, constant-mass
sector recovered. Varying profile: term nonzero on explicit
example, linear in ramp amplitude, bounded using the absolute value of the mass difference.
Known Dirac physics (Jackiw-Rebbi family); novelty claimed only
for C19 derivation route with bounds and fence, not term itself.
-/

namespace LeanPool.DensityGradient

public section

/-- Spinor field. -/
abbrev Spinor := Field × Field

/-- Hamiltonian action. -/
@[expose] def H (r : Field) (psi : Spinor) : Spinor :=
  (fun n => D psi.2 n + r n * psi.1 n,
   fun n => - D psi.1 n - r n * psi.2 n)

/-- Gradient-term operator `-sigma1 (Dr)`. -/
@[expose] def gradTerm (r : Field) (psi : Spinor) : Spinor :=
  (fun n => - D r n * psi.2 n,
   fun n => - D r n * psi.1 n)

theorem H_fst (r:Field)(psi:Spinor)(n:Nat) :
    (H r psi).1 n = D psi.2 n + r n * psi.1 n := rfl
theorem H_snd (r:Field)(psi:Spinor)(n:Nat) :
    (H r psi).2 n = - D psi.1 n - r n * psi.2 n := rfl

/-- Exact square, first component. Every shift explicit.
Continuum limit: `-psi1'' + r^2 psi1 - r' psi2`. -/
theorem H_sq_clean_fst (r:Field)(psi:Spinor)(n:Nat) :
    (H r (H r psi)).1 n
      = - D (D psi.1) n + (r n * r n) * psi.1 n
        - D r n * psi.2 n - D r n * D psi.2 n := by
  unfold H D; grind
theorem H_sq_clean_snd (r:Field)(psi:Spinor)(n:Nat) :
    (H r (H r psi)).2 n
      = - D (D psi.2) n + (r n * r n) * psi.2 n
        - D r n * psi.1 n - D r n * D psi.1 n := by
  unfold H D; grind

/-- Gradient term is exactly the off-diagonal part. -/
theorem gradTerm_fst (r:Field)(psi:Spinor)(n:Nat) :
    (gradTerm r psi).1 n = - D r n * psi.2 n := rfl
theorem gradTerm_snd (r:Field)(psi:Spinor)(n:Nat) :
    (gradTerm r psi).2 n = - D r n * psi.1 n := rfl

/-- Absent at constant density. -/
theorem gradTerm_const (c:Rat)(psi:Spinor) :
    gradTerm (constField c) psi = (constField 0, constField 0) := by
  apply Prod.ext <;> funext n <;>
    simp only [gradTerm, D_const, constField, Rat.neg_zero, Rat.zero_mul]
/-- Constant-density recovery of square: ordinary
`-D^2 + c^2`, no gradient term. -/
theorem H_sq_const_fst (c:Rat)(psi:Spinor)(n:Nat) :
    (H (constField c) (H (constField c) psi)).1 n
      = - D (D psi.1) n + c*c * psi.1 n := by
  rw [H_sq_clean_fst, D_const]
  simp [constField, Rat.sub_eq_add_neg, Rat.add_zero]
theorem H_sq_const_snd (c:Rat)(psi:Spinor)(n:Nat) :
    (H (constField c) (H (constField c) psi)).2 n
      = - D (D psi.2) n + c*c * psi.2 n := by
  rw [H_sq_clean_snd, D_const]
  simp [constField, Rat.sub_eq_add_neg, Rat.add_zero]
/-- Lab calibration recovery: c = 511/1000 gives gap squared
261121/1000000 exactly. -/
theorem lab_gap_sq : (511/1000 : Rat) * (511/1000) = 261121/1000000 := by
  grind

/-- Nonzero on explicit ramp: r n = n/10, psi2 = 1 gives
gradient component -1/10 at every site. -/
theorem gradTerm_ramp_ne_zero (n:Nat) :
    (gradTerm (fun k => (k:Rat)/10) (constField 0, constField 1)).1 n
      = -1/10 := by
  simp [gradTerm, D, constField] <;> grind
/-- Scaling: gradient term linear in ramp amplitude. -/
theorem gradTerm_smul (s:Rat)(r:Field)(psi:Spinor)(n:Nat) :
    (gradTerm (fun k => s * r k) psi).1 n
      = s * (gradTerm r psi).1 n := by
  rw [gradTerm_fst, gradTerm_fst, D_smul]
  grind
theorem gradTerm_smul_snd (s:Rat)(r:Field)(psi:Spinor)(n:Nat) :
    (gradTerm (fun k => s * r k) psi).2 n
      = s * (gradTerm r psi).2 n := by
  rw [gradTerm_snd, gradTerm_snd, D_smul]
  grind
/-- Additivity in profile. -/
theorem gradTerm_add (r q:Field)(psi:Spinor)(n:Nat) :
    (gradTerm (fun k => r k + q k) psi).1 n
      = (gradTerm r psi).1 n + (gradTerm q psi).1 n := by
  rw [gradTerm_fst, gradTerm_fst, gradTerm_fst, D_add]
  grind
/-- Density coupling: gradient of mass profile is kappa times
gradient of density, so the gradient component scales by the same factor. -/
theorem gradTerm_massProfile (kappa:Rat)(rho:Field)(psi:Spinor)(n:Nat) :
    (gradTerm (massProfile kappa rho) psi).1 n
      = kappa * (gradTerm rho psi).1 n := by
  exact gradTerm_smul kappa rho psi n
theorem gradTerm_zero_of_D_zero (r:Field)(psi:Spinor)(n:Nat)
    (h:D r n = 0) : (gradTerm r psi).1 n = 0 := by
  simp [gradTerm, h] <;> grind
theorem gradTerm_zero_of_psi_zero (r:Field)(n:Nat) :
    (gradTerm r (constField 0, constField 0)).1 n = 0 := by
  simp [gradTerm, constField] <;> grind

/-- The absolute gradient component is the product of the absolute mass difference
and the absolute value of the other spinor component. -/
theorem gradTerm_abs (r : Field) (psi : Spinor) (n : Nat) :
    ((gradTerm r psi).1 n).abs = (D r n).abs * (psi.2 n).abs := by
  rw [gradTerm_fst, rat_abs_mul, Rat.abs_neg]

/-- Pointwise bound from bounds on the two absolute values. -/
theorem gradTerm_bound (r : Field) (psi : Spinor) (n : Nat) (B P : Rat)
    (hB : (D r n).abs ≤ B) (hP : (psi.2 n).abs ≤ P) :
    ((gradTerm r psi).1 n).abs ≤ B * P := by
  rw [gradTerm_abs]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hP Rat.abs_nonneg)
    (Rat.mul_le_mul_of_nonneg_right hB (Rat.le_trans Rat.abs_nonneg hP))

/-- Uniform bound over sites from uniform hypotheses. -/
theorem gradTerm_uniform (r : Field) (psi : Spinor) (B P : Rat)
    (hB : ∀ n, (D r n).abs ≤ B) (hP : ∀ n, (psi.2 n).abs ≤ P) :
    ∀ n, ((gradTerm r psi).1 n).abs ≤ B * P :=
  fun n => gradTerm_bound r psi n B P (hB n) (hP n)

/-- Remainder control: shifted mass product differs from r^2 by
exactly `r * Dr`, so its magnitude is the product of their absolute values. -/
theorem shifted_mass_remainder (r:Field)(n:Nat) :
    r (n+1) * r n - r n * r n = D r n * r n := by
  simp [D] <;> grind
theorem shifted_mass_remainder_abs (r:Field)(n:Nat) :
    (r (n+1) * r n - r n * r n).abs = (D r n).abs * (r n).abs := by
  rw [shifted_mass_remainder, rat_abs_mul]
/-- Total deviation from constant-mass square at a site is
gradient term plus shifted-mass remainder, exact decomposition. -/
theorem deviation_decomp (r:Field)(psi:Spinor)(n:Nat) :
    (H r (H r psi)).1 n - (- D (D psi.1) n + r n * r n * psi.1 n)
       = - D r n * psi.2 n - D r n * D psi.2 n := by
  rw [H_sq_clean_fst]; simp [D] <;> grind

end

end LeanPool.DensityGradient
