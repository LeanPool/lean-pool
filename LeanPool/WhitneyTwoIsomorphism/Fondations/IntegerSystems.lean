/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # Integral linear systems and denominators

The adjugate identity survives a change of coefficient rings. For an
integer system with a rational solution and nonzero determinant, each
reduced denominator, and their least common multiple, divides the
absolute value of the determinant. No network hypotheses are needed.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped Matrix

namespace Theorie.Reseaux

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant times a solution after a coefficient change is the
image of the adjugate applied to the original right-hand side. -/
theorem det_mul_solution_of_map [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix ι ι R) (b : ι → R) (x : ι → S)
    (h : f.mapMatrix A *ᵥ x = f ∘ b) (i : ι) :
    f A.det * x i = f ((A.adjugate *ᵥ b) i) := by
  have hvec : (f.mapMatrix A).adjugate *ᵥ (f.mapMatrix A *ᵥ x) =
      (f.mapMatrix A).det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hi := congrFun hvec i
  change ((f.mapMatrix A).adjugate *ᵥ (f.mapMatrix A *ᵥ x)) i =
    (f.mapMatrix A).det * x i at hi
  rw [← f.map_det A] at hi
  have hm := f.map_mulVec A.adjugate b i
  change f ((A.adjugate *ᵥ b) i) =
    (f.mapMatrix A.adjugate *ᵥ (f ∘ b)) i at hm
  rw [f.map_adjugate, ← h] at hm
  exact hi.symm.trans hm.symm

/-- Each reduced denominator of a rational solution of an integer system
    divides the absolute determinant, provided the determinant is nonzero. -/
theorem rat_solution_den_dvd_det (A : Matrix ι ι ℤ) (b : ι → ℤ)
    (x : ι → ℚ) (h : (Int.castRingHom ℚ).mapMatrix A *ᵥ x =
      (Int.castRingHom ℚ) ∘ b) (hdet : A.det ≠ 0) (i : ι) :
    (x i).den ∣ A.det.natAbs := by
  have hs := det_mul_solution_of_map (Int.castRingHom ℚ) A b x h i
  change (A.det : ℚ) * x i = (((A.adjugate *ᵥ b) i : ℤ) : ℚ) at hs
  have hn : (A.det : ℚ) ≠ 0 := by exact_mod_cast hdet
  have hx : x i = (((A.adjugate *ᵥ b) i : ℤ) : ℚ) / (A.det : ℚ) :=
    (eq_div_iff hn).2 (by simpa only [mul_comm] using hs)
  rw [hx, Rat.intCast_div_eq_divInt]
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Rat.den_dvd _ _))

/-- The least common multiple of the reduced denominators also divides
    the absolute determinant. The empty family has least common multiple 1. -/
theorem rat_solution_lcm_den_dvd_det (A : Matrix ι ι ℤ) (b : ι → ℤ)
    (x : ι → ℚ) (h : (Int.castRingHom ℚ).mapMatrix A *ᵥ x =
      (Int.castRingHom ℚ) ∘ b) (hdet : A.det ≠ 0) :
    Finset.univ.lcm (fun i : ι => (x i).den) ∣ A.det.natAbs := by
  apply Finset.lcm_dvd
  intro i _
  exact rat_solution_den_dvd_det A b x h hdet i

end Theorie.Reseaux
