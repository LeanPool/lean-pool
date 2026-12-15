/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P10.Def
public import LeanPool.Dart.Proofs.RingProperties.P155.Def
public import LeanPool.Dart.Proofs.Annihilators.Singular

/-! # Database of Ring Theory logic entry 000420 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

section Reduced

variable [IsReduced R]

/-- In a reduced ring `a * b ^ 2 = 0` already forces `a * b = 0`. -/
theorem reduced_of_mul_sq {a b : R} (h : a * b * b = 0) : a * b = 0 := by
  have hbx : b * (a * b) = 0 := DartLean.IsReduced.mul_eq_zero_comm ‹_› h
  refine IsReduced.eq_zero _ ⟨2, ?_⟩
  rw [pow_two, mul_assoc, hbx, mul_zero]

end Reduced

/-- DART `LOG_000420`: "ring is reduced ===> ring is Armendariz" (Armendariz, *A note on
extensions of Baer and P.P.-rings*, J. Austral. Math. Soc. 18 (1974), Lemma 1).

Proof: a reduced ring is symmetric in zero products and semicommutative
(`DartLean.IsReduced.mul_eq_zero_comm`, `DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero`), and
    satisfies `a * b ^ 2 = 0 → a * b = 0`
(`reduced_of_mul_sq`). Given `f * g = 0`, one shows `f.coeff i * g.coeff j = 0` by strong
induction on `n = i + j` and, inside that, strong induction on `j`: multiplying the vanishing
`n`-th coefficient `∑_{a + b = n} f.coeff a * g.coeff b = 0` on the right by `g.coeff j` kills
every term except `f.coeff i * g.coeff j * g.coeff j` — terms with `b < j` by the inner induction
hypothesis, terms with `b > j` by the outer one plus semicommutativity — leaving
`f.coeff i * g.coeff j * g.coeff j = 0`, hence `f.coeff i * g.coeff j = 0`. -/
@[dart_ring_theorem]
theorem T420 : P10 R → P155 R := by
  dsimp [P10, P155]
  intro hred f g hfg
  have : IsReduced R := hred
  suffices H : ∀ n : ℕ, ∀ i j : ℕ, i + j = n → f.coeff i * g.coeff j = 0 by
    intro i j; exact H (i + j) i j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    have inner : ∀ k : ℕ, ∀ i : ℕ, i + k = n → f.coeff i * g.coeff k = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k IH2 =>
        intro i hik
        have hsum : ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * g.coeff p.2 = 0 := by
          rw [← Polynomial.coeff_mul, hfg, Polynomial.coeff_zero]
        have hmul : ∑ p ∈ Finset.antidiagonal n,
            f.coeff p.1 * g.coeff p.2 * g.coeff k = 0 := by
          rw [← Finset.sum_mul, hsum, zero_mul]
        have hsingle : ∑ p ∈ Finset.antidiagonal n,
            f.coeff p.1 * g.coeff p.2 * g.coeff k
            = f.coeff i * g.coeff k * g.coeff k := by
          refine Finset.sum_eq_single_of_mem (i, k) (by simp [hik]) ?_
          rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          rcases lt_trichotomy b k with hb | hb | hb
          · rw [IH2 b hb a (by omega), zero_mul]
          · exact absurd (Prod.ext (by omega : a = i) hb) hne
          · exact DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero (IH (a + k) (by omega) a k
              rfl) _
        rw [hsingle] at hmul
        exact reduced_of_mul_sq hmul
    intro i j hij
    exact inner j i hij

end DartLean
