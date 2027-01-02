/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
# Products of Hermite polynomials

The product formula for the probabilists' Hermite polynomials `He_n` (Mathlib's
`Polynomial.hermite`),

`He_m He_n = ∑_{r ≤ min(m, n)} r! C(m, r) C(n, r) He_{m + n - 2r}`,

and its coarse form: `He_m He_n` is an integer combination of the `He_k` with `k ≤ m + n` and
`k ≡ m + n` modulo `2`.

## Main definitions

* `hermiteIndices N`: the indices `k ≤ N` with `k ≡ N` modulo `2`.
* `hermiteMulCoeff m n r`: the integer `r! C(m, r) C(n, r)`.

## Main results

* `X_mul_hermite`: `x He_n = He_{n+1} + n He_{n-1}`.
* `hermite_mul_hermite`: the product formula.
* `hermite_mul_hermite_mem_span`: `He_m He_n` lies in the `ℤ`-span of the `He_k`,
  `k ∈ hermiteIndices (m + n)`.
* `exists_hermite_mul_hermite_eq_sum`: the same with explicit integer coefficients.

## Proof

By the three-term recurrence `He_{m+2} = x He_{m+1} - (m + 1) He_m` (Mathlib's
`Polynomial.hermite_add_two`), `He_{m+2} He_n = He_{m+1} (x He_n) - (m + 1) He_m He_n` and
`x He_n = He_{n+1} + n He_{n-1}`; an induction on `m` (for all `n` at once) concludes. For the
coefficients, with `n C(n - 1, r - 1) = r C(n, r)` and Pascal's rule, the recursion is
`c(m + 2, n + 1, r + 1) = c(m + 1, n + 2, r + 1) + (n + 1) c(m + 1, n, r) - (m + 1) c(m, n + 1, r)`
(`hermiteMulCoeff_add_two_succ`).

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge University Press (2012), doi:10.1017/CBO9781139084659 (Hermite
  polynomials and their product formula).
-/

@[expose] public section

open Finset
open scoped Nat

noncomputable section

namespace Polynomial

/-- The indices `k ≤ N` with `k ≡ N` modulo `2`. -/
def hermiteIndices (N : ℕ) : Finset ℕ := (range (N + 1)).filter fun k ↦ k % 2 = N % 2

theorem mem_hermiteIndices {N k : ℕ} : k ∈ hermiteIndices N ↔ k ≤ N ∧ k % 2 = N % 2 := by
  simp [hermiteIndices]

theorem hermiteIndices_subset_add_two (N : ℕ) : hermiteIndices N ⊆ hermiteIndices (N + 2) := by
  intro k hk
  rw [mem_hermiteIndices] at hk ⊢
  omega

/-- `x He_n = He_{n+1} + n He_{n-1}`. -/
theorem X_mul_hermite (n : ℕ) : X * hermite n = hermite (n + 1) + n • hermite (n - 1) := by
  rw [hermite_succ, derivative_hermite, nsmul_eq_mul]
  ring

/-- The `ℤ`-span of the `He_k`, `k ∈ hermiteIndices N`. -/
abbrev hermiteSpan (N : ℕ) : Submodule ℤ ℤ[X] :=
  Submodule.span ℤ (hermite '' ↑(hermiteIndices N))

theorem hermite_mem_hermiteSpan {N k : ℕ} (hk : k ≤ N) (hkN : k % 2 = N % 2) :
    hermite k ∈ hermiteSpan N :=
  Submodule.subset_span ⟨k, mem_hermiteIndices.2 ⟨hk, hkN⟩, rfl⟩

theorem hermiteSpan_mono_add_two (N : ℕ) : hermiteSpan N ≤ hermiteSpan (N + 2) :=
  Submodule.span_mono (Set.image_mono (coe_subset.2 (hermiteIndices_subset_add_two N)))

theorem X_mul_hermite_mem (n : ℕ) : X * hermite n ∈ hermiteSpan (n + 1) := by
  rw [X_mul_hermite]
  refine Submodule.add_mem _ (hermite_mem_hermiteSpan le_rfl rfl) ?_
  rcases n with _ | n
  · simp
  · exact Submodule.smul_of_tower_mem _ _ (hermite_mem_hermiteSpan (by omega) (by omega))

/-- **Product of two Hermite polynomials**: `He_m He_n` is an integer combination of the `He_k`
with `k ≤ m + n` and `k ≡ m + n` modulo `2`. -/
theorem hermite_mul_hermite_mem_span (m n : ℕ) :
    hermite m * hermite n ∈ hermiteSpan (m + n) := by
  suffices h : ∀ m n, hermite m * hermite n ∈ hermiteSpan (m + n) ∧
      hermite (m + 1) * hermite n ∈ hermiteSpan (m + 1 + n) from (h m n).1
  intro m
  induction m with
  | zero =>
    intro n
    refine ⟨?_, ?_⟩
    · rw [hermite_zero, C_1, one_mul, zero_add]
      exact hermite_mem_hermiteSpan le_rfl rfl
    · rw [hermite_one, zero_add, add_comm]
      exact X_mul_hermite_mem n
  | succ m ih =>
    intro n
    refine ⟨(ih n).2, ?_⟩
    have e : hermite (m + 1 + 1) * hermite n =
        hermite (m + 1) * hermite (n + 1) + n • (hermite (m + 1) * hermite (n - 1)) -
          (m + 1) • (hermite m * hermite n) := by
      rw [hermite_add_two, sub_mul, mul_assoc, mul_left_comm X, X_mul_hermite, mul_add,
        mul_smul_comm, nsmul_eq_mul (m + 1), mul_assoc]
      push_cast
      rfl
    rw [e]
    refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · have h := (ih (n + 1)).2
      rwa [show m + 1 + (n + 1) = m + 1 + 1 + n by omega] at h
    · rcases n with _ | n
      · simp
      · refine Submodule.smul_of_tower_mem _ _ ?_
        have h := hermiteSpan_mono_add_two _ (ih n).2
        rwa [show m + 1 + n + 2 = m + 1 + 1 + (n + 1) by omega] at h
    · refine Submodule.smul_of_tower_mem _ _ ?_
      have h := hermiteSpan_mono_add_two _ (ih n).1
      rwa [show m + n + 2 = m + 1 + 1 + n by omega] at h

/-- **Product of two Hermite polynomials**, with coefficients:
`He_m He_n = ∑_{k ≤ m + n, k ≡ m + n} c_k He_k` for some integers `c_k`. -/
theorem exists_hermite_mul_hermite_eq_sum (m n : ℕ) :
    ∃ c : ℕ → ℤ, hermite m * hermite n = ∑ k ∈ hermiteIndices (m + n), c k • hermite k := by
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_image_finset_iff_exists_fun' ℤ).1 (hermite_mul_hermite_mem_span m n)
  exact ⟨c, hc.symm⟩

/-! ### The product formula with its coefficients -/

/-- The coefficient `r! C(m, r) C(n, r)` of `He_{m+n-2r}` in `He_m He_n`. -/
def hermiteMulCoeff (m n r : ℕ) : ℤ := (r ! * m.choose r * n.choose r : ℕ)

/-- The terms `r > n` of the product formula vanish. -/
theorem sum_range_hermiteMulCoeff_eq (m n : ℕ) {K : ℕ} (hK : n + 1 ≤ K) :
    ∑ r ∈ range K, hermiteMulCoeff m n r • hermite (m + n - 2 * r) =
      ∑ r ∈ range (n + 1), hermiteMulCoeff m n r • hermite (m + n - 2 * r) := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hK) fun r _ hr ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hr
  simp [hermiteMulCoeff, Nat.choose_eq_zero_of_lt (by omega : n < r)]

/-- The recursion of the coefficients of the product formula. -/
theorem hermiteMulCoeff_add_two_succ (m n r : ℕ) :
    hermiteMulCoeff (m + 2) (n + 1) (r + 1) =
      hermiteMulCoeff (m + 1) (n + 2) (r + 1) + (n + 1) * hermiteMulCoeff (m + 1) n r -
        (m + 1) * hermiteMulCoeff m (n + 1) r := by
  have h3 := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq n r)
  have h4 := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq m r)
  have h1 : (m + 2).choose (r + 1) = (m + 1).choose r + (m + 1).choose (r + 1) :=
    Nat.choose_succ_succ' (m + 1) r
  have h2 : (n + 2).choose (r + 1) = (n + 1).choose r + (n + 1).choose (r + 1) :=
    Nat.choose_succ_succ' (n + 1) r
  simp only [hermiteMulCoeff, h1, h2, Nat.factorial_succ]
  push_cast at h3 h4 ⊢
  linear_combination (-(r ! : ℤ) * ((m + 1).choose r : ℤ)) * h3 +
    ((r ! : ℤ) * ((n + 1).choose r : ℤ)) * h4

/-- **The product formula for Hermite polynomials**:
`He_m He_n = ∑_{r ≤ n} r! C(m, r) C(n, r) He_{m+n-2r}` (the terms `r > min(m, n)` vanish). -/
theorem hermite_mul_hermite (m n : ℕ) :
    hermite m * hermite n =
      ∑ r ∈ range (n + 1), hermiteMulCoeff m n r • hermite (m + n - 2 * r) := by
  have P0 (m : ℕ) : hermite m * hermite 0 =
      ∑ r ∈ range (0 + 1), hermiteMulCoeff m 0 r • hermite (m + 0 - 2 * r) := by
    simp [hermiteMulCoeff]
  suffices h : ∀ m, (∀ n, hermite m * hermite n =
      ∑ r ∈ range (n + 1), hermiteMulCoeff m n r • hermite (m + n - 2 * r)) ∧
      (∀ n, hermite (m + 1) * hermite n =
      ∑ r ∈ range (n + 1), hermiteMulCoeff (m + 1) n r • hermite (m + 1 + n - 2 * r)) from
    (h m).1 n
  intro m
  induction m with
  | zero =>
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by
        simp [hermiteMulCoeff, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr)]) (by simp)]
      simp [hermiteMulCoeff]
    · rcases n with _ | n
      · exact P0 _
      · rw [hermite_one, X_mul_hermite, Finset.sum_range_succ', Finset.sum_range_succ',
          Finset.sum_eq_zero fun r _ ↦ by
            simp [hermiteMulCoeff, Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2)]]
        simp only [add_comm, add_tsub_cancel_right, ← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_add,
          Nat.cast_one, zsmul_eq_mul, Int.cast_add, Int.cast_natCast, Int.cast_one,
          hermiteMulCoeff, zero_add, Nat.factorial_one, Nat.choose_self, mul_one,
          Nat.choose_one_right, one_mul, Nat.factorial_zero, Nat.choose_succ_self_right,
          Nat.choose_zero_right, mul_zero, tsub_zero, one_smul]
        rw [show 1 + (n + 1) - 2 = n by omega]
        ring
  | succ m ih =>
    refine ⟨ih.2, fun n ↦ ?_⟩
    rcases n with _ | n
    · exact P0 _
    have e : hermite (m + 1 + 1) * hermite (n + 1) =
        hermite (m + 1) * hermite (n + 2) + (n + 1) • (hermite (m + 1) * hermite n) -
          (m + 1) • (hermite m * hermite (n + 1)) := by
      rw [hermite_add_two, sub_mul, mul_assoc, mul_left_comm X, X_mul_hermite, mul_add,
        mul_smul_comm, nsmul_eq_mul (m + 1), mul_assoc, Nat.add_sub_cancel]
      push_cast
      rfl
    rw [e, ih.2 (n + 2), ih.2 n, ih.1 (n + 1),
      ← sum_range_hermiteMulCoeff_eq (m + 1 + 1) (n + 1) (K := n + 2 + 1) (by omega),
      ← sum_range_hermiteMulCoeff_eq (m + 1) n (K := n + 1 + 1) (by omega),
      Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ' _ (n + 2), Finset.smul_sum,
      Finset.smul_sum]
    have key (r : ℕ) : hermiteMulCoeff (m + 1 + 1) (n + 1) (r + 1) •
        hermite (m + 1 + 1 + (n + 1) - 2 * (r + 1)) =
        hermiteMulCoeff (m + 1) (n + 2) (r + 1) • hermite (m + 1 + (n + 2) - 2 * (r + 1)) +
          (n + 1) • (hermiteMulCoeff (m + 1) n r • hermite (m + 1 + n - 2 * r)) -
          (m + 1) • (hermiteMulCoeff m (n + 1) r • hermite (m + (n + 1) - 2 * r)) := by
      rw [show m + 1 + 1 + (n + 1) - 2 * (r + 1) = m + n + 1 - 2 * r by omega,
        show m + 1 + (n + 2) - 2 * (r + 1) = m + n + 1 - 2 * r by omega,
        show m + 1 + n - 2 * r = m + n + 1 - 2 * r by omega,
        show m + (n + 1) - 2 * r = m + n + 1 - 2 * r by omega,
        ← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, smul_smul,
        ← add_smul, ← sub_smul, hermiteMulCoeff_add_two_succ]
      push_cast
      ring_nf
    have h0 : hermiteMulCoeff (m + 1 + 1) (n + 1) 0 • hermite (m + 1 + 1 + (n + 1) - 2 * 0) =
        hermiteMulCoeff (m + 1) (n + 2) 0 • hermite (m + 1 + (n + 2) - 2 * 0) := by
      rw [show m + 1 + 1 + (n + 1) - 2 * 0 = m + 1 + (n + 2) - 2 * 0 by omega]
      simp [hermiteMulCoeff]
    rw [Finset.sum_congr rfl fun r _ ↦ key r, Finset.sum_sub_distrib, Finset.sum_add_distrib, h0]
    abel

end Polynomial
