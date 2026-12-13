/-
Copyright (c) 2026 Michel Hua, GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua, GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

/-!
# Points of the conic `x² + d y² = 1` over a finite field

Adapted and generalized from GrothendieckArchivesProofs.

Let `F` be a finite field with `q` elements, of odd characteristic, with quadratic character `χ`,
and let `d ≠ 0`. The affine conic `x² + d y² = 1` has `q − χ(−d)` points over `F`: `q + 1` minus
the `1 + χ(−d)` points at infinity, where `x² + d y² = 0`. For `F = ℤ/p`, `p` an odd prime not
dividing `d`, this is `p − (−d/p)`. The source proved the case `d = 3` through the Jacobi sum
`J(χ, χ) = −χ(−1)`; here the count is read off Tau Ceti's count of the solutions of a diagonal
quadratic equation in two variables.

## Main statements

* `FiniteField.card_sq_add_mul_sq_eq_one`: `#{(x, y) | x² + d y² = 1} = q − χ(−d)`.
* `ZMod.card_sq_add_mul_sq_eq_one`: `#{(x, y) ∈ (ℤ/p)² | x² + d y² = 1} = p − (−d/p)`.
-/

public section

open Finset

namespace FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Points of the conic `x² + d y² = 1` over a finite field.** Over a finite field `F` of odd
characteristic with `q` elements, for `d ≠ 0`, the equation `x² + d y² = 1` has `q − χ(−d)`
solutions, where `χ` is the quadratic character of `F`. -/
theorem card_sq_add_mul_sq_eq_one (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    (#{x : F × F | x.1 ^ 2 + d * x.2 ^ 2 = 1} : ℤ) =
      Fintype.card F - quadraticChar F (-d) := by
  have hw : ∀ i, (![1, d] : Fin 2 → F) i ≠ 0 := by
    intro i; fin_cases i
    · exact one_ne_zero
    · exact hd
  have h := TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_two hF (m := 0)
    (by simp) hw 1
  have hcard : #{x : Fin 2 → F | ∑ i, (![1, d] : Fin 2 → F) i * x i ^ 2 = 1} =
      #{x : F × F | x.1 ^ 2 + d * x.2 ^ 2 = 1} := by
    refine card_bij' (fun x _ ↦ (x 0, x 1)) (fun x _ ↦ ![x.1, x.2]) ?_ ?_ ?_ ?_
    · intro x hx
      simpa [Fin.sum_univ_two] using hx
    · intro x hx
      simpa [Fin.sum_univ_two] using hx
    · intro x _
      ext i; fin_cases i <;> rfl
    · intro x _
      rfl
  rw [hcard] at h
  rw [h]
  simp [Fin.prod_univ_two, sub_eq_add_neg]

end FiniteField

namespace ZMod

/-- **Points of `x² + d y² = 1` modulo a prime.** For an odd prime `p` and an integer `d` prime
to `p`, the congruence `x² + d y² ≡ 1 (mod p)` has `p − (−d/p)` solutions. -/
theorem card_sq_add_mul_sq_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {d : ℤ}
    (hd : (d : ZMod p) ≠ 0) :
    (#{x : ZMod p × ZMod p | x.1 ^ 2 + d * x.2 ^ 2 = 1} : ℤ) = p - legendreSym p (-d) := by
  rw [FiniteField.card_sq_add_mul_sq_eq_one (by rwa [ZMod.ringChar_zmod_n]) hd, ZMod.card,
    legendreSym, Int.cast_neg]

end ZMod
