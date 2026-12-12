/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.NormNum

/-!
# The Legendre symbol `(3/p)`

For an odd prime `p = 2n + 1`, quadratic reciprocity gives `(3/p) = (−1)ⁿ (p/3)`, and `(p/3)`
depends only on `p mod 3`. Hence `3` is a quadratic residue of `p` exactly when `p ≡ ±1 (mod 12)`,
and a non-residue exactly when `p ≡ ±5 (mod 12)`; in terms of `n`, when `n ≡ 0, 5` and
`n ≡ 2, 3 (mod 6)` respectively.

## Main statements

* `legendreSym.at_three`: `(3/p) = (−1)ⁿ (p/3)` for `p = 2n + 1` prime.
* `legendreSym.three_of_emod_eq_one`, `legendreSym.three_of_emod_eq_two`: `(x/3)`.
* `legendreSym.at_three_eq_one`: `(3/p) = 1` for `n ≡ 0, 5 (mod 6)`.
* `legendreSym.at_three_eq_neg_one`: `(3/p) = −1` for `n ≡ 2, 3 (mod 6)`.
-/

public section

namespace legendreSym

theorem three_of_emod_eq_one {x : ℤ} (h : x % 3 = 1) : legendreSym 3 x = 1 := by
  have h' : x % ((3 : ℕ) : ℤ) = 1 := by exact_mod_cast h
  rw [legendreSym.mod 3 x, h', legendreSym.at_one]

theorem three_of_emod_eq_two {x : ℤ} (h : x % 3 = 2) : legendreSym 3 x = -1 := by
  have h' : x % ((3 : ℕ) : ℤ) = 2 := by exact_mod_cast h
  rw [legendreSym.mod 3 x, h', legendreSym.at_two (p := 3) (by decide),
    ZMod.χ₈_nat_eq_if_mod_eight]
  decide

variable {n : ℕ} [Fact (2 * n + 1).Prime]

theorem at_three :
    legendreSym (2 * n + 1) 3 = (-1) ^ n * legendreSym 3 ((2 * n + 1 : ℕ) : ℤ) := by
  have h := legendreSym.quadratic_reciprocity' (p := 3) (q := 2 * n + 1) (by decide)
    (by omega)
  have e : 3 / 2 * ((2 * n + 1) / 2) = n := by
    rw [show (3 : ℕ) / 2 = 1 from rfl, one_mul]; omega
  rw [e, Nat.cast_ofNat] at h
  exact h

theorem at_three_eq_one (h : n % 6 = 0 ∨ n % 6 = 5) :
    legendreSym (2 * n + 1) 3 = 1 := by
  rw [at_three (n := n)]
  rcases h with h | h
  · have he : Even n := ⟨n / 2, by omega⟩
    have h3 : ((2 * n + 1 : ℕ) : ℤ) % 3 = 1 := by push_cast; omega
    rw [he.neg_one_pow, three_of_emod_eq_one h3, one_mul]
  · have ho : Odd n := ⟨n / 2, by omega⟩
    have h3 : ((2 * n + 1 : ℕ) : ℤ) % 3 = 2 := by push_cast; omega
    rw [ho.neg_one_pow, three_of_emod_eq_two h3]
    norm_num

theorem at_three_eq_neg_one (h : n % 6 = 2 ∨ n % 6 = 3) :
    legendreSym (2 * n + 1) 3 = -1 := by
  rw [at_three (n := n)]
  rcases h with h | h
  · have he : Even n := ⟨n / 2, by omega⟩
    have h3 : ((2 * n + 1 : ℕ) : ℤ) % 3 = 2 := by push_cast; omega
    rw [he.neg_one_pow, three_of_emod_eq_two h3, one_mul]
  · have ho : Odd n := ⟨n / 2, by omega⟩
    have h3 : ((2 * n + 1 : ℕ) : ℤ) % 3 = 1 := by push_cast; omega
    rw [ho.neg_one_pow, three_of_emod_eq_one h3, mul_one]

end legendreSym
