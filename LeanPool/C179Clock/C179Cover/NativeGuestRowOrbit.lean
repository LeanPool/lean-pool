/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeGuestColumnOrbit
public import LeanPool.C179Clock.C179Cover.NativeDeckAction
public import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Native Guest Row Orbit. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The signed diagonal map identifying a Lorentz vector with its pairing covector. -/
def guestCovector : CoverVector →ₗ[ℝ] CoverVector :=
  (Matrix.diagonal (![1, -1, -1] : CoverVector)).mulVecLin

private theorem guest_covector_entry (x : CoverVector) (i : Fin 3) :
    guestCovector x i = (![1, -1, -1] : CoverVector) i * x i :=
  Matrix.mulVec_diagonal _ x i

theorem guest_covector_literal (x : CoverVector) :
    guestCovector x = ![x 0, -x 1, -x 2] := by
  funext i
  rw [guest_covector_entry]
  fin_cases i <;> simp [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem guest_covector_twice (x : CoverVector) : guestCovector (guestCovector x) = x := by
  funext i
  have hi : (![1, -1, -1] : CoverVector) i * (![1, -1, -1] : CoverVector) i = 1 := by
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  rw [guest_covector_entry, guest_covector_entry, ← mul_assoc, hi, one_mul]

/-- A guest pairing covector acts by the Lorentz pairing. -/
theorem guest_covector_dot (x y : CoverVector) :
    dotProduct (guestCovector x) y = lorentzPair x y := by
  rw [guest_covector_literal, Matrix.vec3_dotProduct]
  change x 0 * y 0 + (-x 1) * y 1 + (-x 2) * y 2 =
    x 0 * y 0 - x 1 * y 1 - x 2 * y 2
  ring

/-- The guest port covector multiplied on the right by a native guest deck matrix. -/
def nativeGuestRow (Λ : Subgroup PGL(2, ℝ)) (u : ℍ) (g : Λ) : CoverVector :=
  Matrix.vecMul (guestCovector (futurePort u)) (actualDeckMatrix (g : PGL(2, ℝ)))

private theorem actual_guest_row_dot (Λ : Subgroup PGL(2, ℝ)) (u w : ℍ) (g : Λ) :
    dotProduct (nativeGuestRow Λ u g) (futurePort w) =
      dotProduct (guestCovector (futurePort (g⁻¹ • u))) (futurePort w) := by
  have he : (actualDeckMatrix (g : PGL(2, ℝ))).mulVec (futurePort w) = futurePort (g • w) :=
    actual_deck_intertwines (g : PGL(2, ℝ)) w
  have hd : dist u (g • w) = dist (g⁻¹ • u) w := by
    simpa only [inv_smul_smul] using (subgroup_dist Λ g⁻¹ u (g • w)).symm
  calc
    _ = dotProduct (guestCovector (futurePort u))
          ((actualDeckMatrix (g : PGL(2, ℝ))).mulVec (futurePort w)) :=
      (Matrix.dotProduct_mulVec (guestCovector (futurePort u)) _ (futurePort w)).symm
    _ = lorentzPair (futurePort u) (futurePort (g • w)) := by
      rw [he, guest_covector_dot]
    _ = Real.cosh (dist u (g • w)) := actual_port_pair_cosh u (g • w)
    _ = Real.cosh (dist (g⁻¹ • u) w) := congrArg Real.cosh hd
    _ = lorentzPair (futurePort (g⁻¹ • u)) (futurePort w) :=
      (actual_port_pair_cosh (g⁻¹ • u) w).symm
    _ = _ := (guest_covector_dot _ _).symm

theorem actual_guest_row_eq_inverse_covector
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (u : ℍ) (g : Λ) :
    nativeGuestRow Λ u g = guestCovector (futurePort (g⁻¹ • u)) := by
  apply (dotProductEquiv ℝ (Fin 3)).injective
  apply LinearMap.ext_on (original_guest_future_orbit_span Λ hD h0 u)
  rintro _ ⟨a, rfl⟩
  exact actual_guest_row_dot Λ u (a • u) g

theorem original_guest_row_orbit_span
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (u : ℍ) :
    Submodule.span ℝ (Set.range (nativeGuestRow Λ u)) = ⊤ := by
  have hset : Set.range (nativeGuestRow Λ u) =
      guestCovector '' Set.range (fun g : Λ => futurePort (g • u)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨futurePort (a⁻¹ • u), ⟨a⁻¹, rfl⟩,
        (actual_guest_row_eq_inverse_covector Λ hD h0 u a).symm⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨a⁻¹, ?_⟩
      rw [actual_guest_row_eq_inverse_covector Λ hD h0, inv_inv]
  rw [hset, ← Submodule.map_span, original_guest_future_orbit_span Λ hD h0 u, Submodule.map_top]
  exact LinearMap.range_eq_top.2 (fun x => ⟨guestCovector x, guest_covector_twice x⟩)

end
end C179Cover
