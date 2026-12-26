/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors : Joseph Bolle
-/

module

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Background density coupling, variation and Hessian

Finite lattice sites `Nat`, fields `Nat -> Rat`. Background density
`rho`, declared coupling `r = kappa * rho` per sector (kappa a
declared input; calibration fixes kappa at lab density, it is not
derived). Quadratic action density at a site for perturbation `u`
with forward difference `Du`:
`A = (Du)^2 + r(rho)^2 * u^2` up to overall sign conventions.
First variation in `u` and second variation (Hessian) are computed
exactly as polynomial identities in the perturbation parameter.
C19 link: this is the sector readout form; deriving kappa and the
prepared background from full C19 action remains open (README).
-/

namespace LeanPool.DensityGradient

public section

/-- Field on lattice sites. -/
abbrev Field := Nat -> Rat

/-- Forward difference. -/
@[expose] def D (f : Field) : Field := fun n => f (n + 1) - f n
/-- Multiplication operator by a profile. -/
@[expose] def mulOp (r : Field) (f : Field) : Field := fun n => r n * f n
/-- Constant field. -/
@[expose] def constField (c : Rat) : Field := fun _ => c
/-- Density-set mass profile, declared coupling kappa. -/
@[expose] def massProfile (kappa : Rat) (rho : Field) : Field :=
  fun n => kappa * rho n

theorem D_const (c : Rat) : D (constField c) = constField 0 :=
  fwdDiff_const (1 : Nat) c

theorem D_add (f g : Field) : D (fun n => f n + g n) = fun n => D f n + D g n :=
  fwdDiff_add 1 f g

theorem D_smul (s : Rat) (f : Field) : D (fun n => s * f n) = fun n => s * D f n :=
  fwdDiff_const_smul 1 s f

/-- Leibniz rule: the source of the gradient term. -/
theorem D_mulOp (r f : Field) (n : Nat) :
    D (mulOp r f) n = r (n + 1) * D f n + D r n * f n := by
  unfold D mulOp
  ring

theorem D_mulOp' (r f : Field) (n : Nat) :
    D (mulOp r f) n = r n * D f n + D r n * f (n + 1) := by
  unfold D mulOp
  ring

/-- Commutator `[D, r] f = (Dr) f` shifted form, exact. -/
theorem commutator (r f : Field) (n : Nat) :
    D (mulOp r f) n - r (n + 1) * D f n = D r n * f n := by
  rw [D_mulOp]
  simp

theorem commutator_const (c : Rat) (f : Field) (n : Nat) :
    D (mulOp (constField c) f) n - c * D f n = 0 := by
  change D (mulOp (constField c) f) n - constField c (n + 1) * D f n = 0
  rw [commutator, D_const]
  simp [constField]

theorem massProfile_const (kappa c : Rat) :
    massProfile kappa (constField c) = constField (kappa * c) := rfl

theorem D_massProfile (kappa : Rat) (rho : Field) :
    D (massProfile kappa rho) = fun n => kappa * D rho n :=
  D_smul kappa rho

theorem massProfile_add (kappa : Rat) (rho sigma : Field) :
    massProfile kappa (fun n => rho n + sigma n) =
      fun n => massProfile kappa rho n + massProfile kappa sigma n :=
  funext fun _ => mul_add _ _ _

/-- Site action density. -/
@[expose] def siteAction (r u du : Rat) : Rat := du * du + r * r * (u * u)
/-- First variation: coefficient of epsilon. -/
theorem siteAction_variation (r u du v dv eps : Rat) :
    siteAction r (u + eps * v) (du + eps * dv)
      = siteAction r u du
        + eps * (2 * du * dv + 2 * r * r * u * v)
        + eps * eps * siteAction r v dv := by
  unfold siteAction
  ring
/-- Hessian: second variation is exactly `2 * siteAction r v dv`,
independent of base point `u, du` (quadratic action). -/
theorem siteAction_hessian (r u du v dv eps : Rat) :
    siteAction r (u + eps * v) (du + eps * dv)
      + siteAction r (u - eps * v) (du - eps * dv)
      - 2 * siteAction r u du
      = 2 * eps * eps * siteAction r v dv := by
  unfold siteAction
  ring
/-- Variation with respect to density coupling: changing kappa
changes action through `r^2` only at fixed background. -/
theorem siteAction_kappa (kappa rho u du eps : Rat) :
    siteAction ((kappa + eps) * rho) u du
      = siteAction (kappa * rho) u du
        + eps * (2 * kappa * rho * rho * (u * u))
        + eps * eps * (rho * rho * (u * u)) := by
  unfold siteAction
  ring
theorem siteAction_nonneg_of_sq (r u du : Rat) : 0 ≤ siteAction r u du :=
  add_nonneg (mul_self_nonneg du) (mul_nonneg (mul_self_nonneg r) (mul_self_nonneg u))
theorem siteAction_zero_field (r : Rat) : siteAction r 0 0 = 0 := by
  simp [siteAction]
theorem siteAction_mass_only (r u : Rat) :
    siteAction r u 0 = r * r * (u * u) := by simp [siteAction]
theorem siteAction_kinetic_only (u du : Rat) :
    siteAction 0 u du = du * du := by simp [siteAction]
/-- Constant density recovery at action level: r constant gives
ordinary constant-mass quadratic action. -/
theorem siteAction_const_recovery (kappa c u du : Rat) :
    siteAction (massProfile kappa (constField c) 0) u du
      = du * du + (kappa * c) * (kappa * c) * (u * u) := rfl

/-- Heavy-sector mass readout at the modeled density ratio `x`. The coefficient
`511 / 1000` is the declared calibration at unit density. -/
@[expose] def sectorA (x : Rat) : Rat := (511 / 1000) * x
/-- Light-sector mass readout at density ratio `x`, with the declared
baseline `1 / 10^7` and relative density coefficient `1 / 20`. -/
@[expose] def sectorB (x : Rat) : Rat := (1 / 10000000) * (1 + (1 / 20) * x)
theorem sectorA_lab : sectorA 1 = 511 / 1000 := Rat.mul_one _
theorem sectorB_lab : sectorB 1 = 21 / 200000000 := by norm_num [sectorB]
theorem sectorA_pos {x : Rat} (hx : 0 < x) : 0 < sectorA x := by
  exact mul_pos (by norm_num) hx
theorem sectorB_pos {x : Rat} (hx : 0 ≤ x) : 0 < sectorB x := by
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (by norm_num) hx))
theorem sectorA_linear (x y : Rat) : sectorA (x + y) = sectorA x + sectorA y :=
  mul_add _ _ _
theorem sectorA_smul (s x : Rat) : sectorA (s * x) = s * sectorA x :=
  mul_left_comm _ _ _
/-- Sector gradient: D of sector A profile is kappa_A * D rho,
kappa_A = 511 / 1000 exactly. -/
theorem D_sectorA (rho : Field) :
    D (fun n => sectorA (rho n)) = fun n => (511 / 1000) * D rho n :=
  D_smul _ rho
theorem D_sectorB (rho : Field) :
    D (fun n => sectorB (rho n)) = fun n => (1 / 200000000) * D rho n := by
  funext n
  unfold D sectorB
  ring
/-- Heavy sector gradient dominates light sector gradient by
factor 102200000 / 1000 at same density gradient (exact ratio of
couplings 511 / 1000 vs 1 / 200000000). -/
theorem sector_gradient_ratio :
    (511 / 1000 : Rat) = 102200000 * (1 / 200000000) := by norm_num

end

end LeanPool.DensityGradient
