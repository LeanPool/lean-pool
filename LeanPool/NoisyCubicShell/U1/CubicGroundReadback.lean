/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicGroundPeriodicWitness

/-! # Cubic Ground Readback -/

@[expose] public section

namespace U1.Chi
open Finset Polynomial
noncomputable section

/-- Linear evaluation of a polynomial against the complete one-dimensional axis
of an arbitrary original ground configuration, with no periodic assumption. -/
def groundAxisLinear (h : Site → ZMod 2) : BinaryPoly →ₗ[ZMod 2] ZMod 2 :=
  Polynomial.lsum (R := ZMod 2)
    (fun n => LinearMap.smulRight LinearMap.id (h ((n : ℤ), 0, 0)))

theorem groundAxisLinear_Xpow (h : Site → ZMod 2) (n : ℕ) :
    groundAxisLinear h (Polynomial.X ^ n) = h ((n : ℤ), 0, 0) :=
  by
  rw [← one_mul (Polynomial.X ^ n), ← Polynomial.C_1, Polynomial.C_mul_X_pow_eq_monomial]
  simp [groundAxisLinear, Polynomial.sum_monomial_index]

/-- In characteristic two any exact local sum constraint solves for the third term. -/
theorem ground_add_of_sum_zero {a b c : ZMod 2} (h : a + b + c = 0) : c = a + b :=
  by
  have he (x : ZMod 2) : x + x = 0 := by decide +revert
  linear_combination h - he (a + b)

theorem groundPoly_nats (i j k : ℕ) :
    groundPoly ((i : ℤ), (j : ℤ), (k : ℤ)) =
      Polynomial.X ^ i * (Polynomial.X + 1) ^ j * (Polynomial.X ^ 2 + Polynomial.X + 1) ^ k :=
  by simp [groundPoly]

/-- The checked local binary constraints determine the complete positive-lattice
word by its axis and enforce the genuine rational labels on every finite parity. -/
theorem ground_readback_nats (h : Site → ZMod 2) (hh : cubicGroundChecks h) (i j k : ℕ) :
    groundAxisLinear h (groundPoly ((i : ℤ), (j : ℤ), (k : ℤ))) =
      h ((i : ℤ), (j : ℤ), (k : ℤ)) :=
  by
  induction k generalizing i j with
  | zero =>
    induction j generalizing i with
    | zero => simpa [groundPoly] using groundAxisLinear_Xpow h i
    | succ j ih =>
      have he := ground_add_of_sum_zero (hh ((i : ℤ), (j : ℤ), 0)).1
      have hrec :
        h ((i : ℤ), ((j + 1 : ℕ) : ℤ), 0) =
          h ((i : ℤ), (j : ℤ), 0) + h (((i + 1 : ℕ) : ℤ), (j : ℤ), 0) :=
        by simpa [Prod.fst_add, Prod.snd_add, Nat.cast_succ] using he
      have hpoly :
        groundPoly ((i : ℤ), ((j + 1 : ℕ) : ℤ), 0) =
          groundPoly ((i : ℤ), (j : ℤ), 0) + groundPoly (((i + 1 : ℕ) : ℤ), (j : ℤ), 0) :=
        by
        simp [groundPoly, pow_succ]
        ring
      change
        groundAxisLinear h (groundPoly ((i : ℤ), ((j + 1 : ℕ) : ℤ), 0)) =
          h ((i : ℤ), ((j + 1 : ℕ) : ℤ), 0)
      rw [hpoly, map_add,
        show groundAxisLinear h (groundPoly ((i : ℤ), (j : ℤ), 0)) = h ((i : ℤ), (j : ℤ), 0)
          from ih i,
        show
          groundAxisLinear h (groundPoly (((i + 1 : ℕ) : ℤ), (j : ℤ), 0)) =
            h (((i + 1 : ℕ) : ℤ), (j : ℤ), 0)
          from ih (i + 1),
        hrec]
  | succ k
    ih =>
    have he := ground_add_of_sum_zero (hh ((i : ℤ), (j : ℤ), (k : ℤ))).2
    have hrec :
      h ((i : ℤ), (j : ℤ), ((k + 1 : ℕ) : ℤ)) =
        h ((i : ℤ), (j : ℤ), (k : ℤ)) + h (((i + 1 : ℕ) : ℤ), ((j + 1 : ℕ) : ℤ), (k : ℤ)) :=
      by simpa [Prod.fst_add, Prod.snd_add, Nat.cast_succ] using he
    have hpoly :
      groundPoly ((i : ℤ), (j : ℤ), ((k + 1 : ℕ) : ℤ)) =
        groundPoly ((i : ℤ), (j : ℤ), (k : ℤ)) +
          groundPoly (((i + 1 : ℕ) : ℤ), ((j + 1 : ℕ) : ℤ), (k : ℤ)) :=
      by
      simp only [groundPoly_nats, pow_succ]
      ring
    rw [hpoly, map_add, ih, ih, hrec]

theorem ground_readback_nonneg (h : Site → ZMod 2) (hh : cubicGroundChecks h) (p : Site)
    (hp : 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) : groundAxisLinear h (groundPoly p) = h p :=
  by
  rcases p with ⟨x, y, z⟩
  have e₁ : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hp.1
  have e₂ : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hp.2.1
  have e₃ : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hp.2.2
  simpa only [e₁, e₂, e₃] using ground_readback_nats h hh x.toNat y.toNat z.toNat

end
end U1.Chi
