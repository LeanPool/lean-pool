/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.Proofs.RingProperties.P46.Def

/-! # Database of Ring Theory logic entry 000125 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Bumping a right strong-π-regularity witness up to a larger exponent: if `aⁿ = aⁿ⁺¹ b`
then the same `b` works for every exponent `≥ n`. -/
private theorem T125_bump_right {a b : R} {n : ℕ} (h : a ^ n = a ^ (n + 1) * b) (j : ℕ) :
    a ^ (j + n) = a ^ (j + n + 1) * b := by
  calc a ^ (j + n) = a ^ j * a ^ n := pow_add a j n
    _ = a ^ j * (a ^ (n + 1) * b) := by rw [← h]
    _ = a ^ j * a ^ (n + 1) * b := by rw [mul_assoc]
    _ = a ^ (j + n + 1) * b := by rw [← pow_add, ← Nat.add_assoc]

/-- Mirror image of `T125_bump_right`, for a left witness `aᵐ = z aᵐ⁺¹`. -/
private theorem T125_bump_left {a z : R} {m : ℕ} (h : a ^ m = z * a ^ (m + 1)) (j : ℕ) :
    a ^ (m + j) = z * a ^ (m + j + 1) := by
  calc a ^ (m + j) = a ^ m * a ^ j := pow_add a m j
    _ = z * a ^ (m + 1) * a ^ j := by rw [← h]
    _ = z * (a ^ (m + 1) * a ^ j) := by rw [mul_assoc]
    _ = z * a ^ (m + j + 1) := by
        rw [← pow_add]
        congr 2
        omega

/-- Iterating `aⁿ = aⁿ⁺¹ b`: `aⁿ = aⁿ⁺ᵏ bᵏ` for every `k`. -/
private theorem T125_iter_right {a b : R} {n : ℕ} (h : a ^ n = a ^ (n + 1) * b) (k : ℕ) :
    a ^ n = a ^ (n + k) * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : a ^ (n + k) = a ^ (n + k + 1) * b := by
        have := T125_bump_right h k
        rwa [Nat.add_comm k n] at this
      calc a ^ n = a ^ (n + k) * b ^ k := ih
        _ = a ^ (n + k + 1) * b * b ^ k := by rw [← hstep]
        _ = a ^ (n + (k + 1)) * (b * b ^ k) := by rw [mul_assoc, ← Nat.add_assoc]
        _ = a ^ (n + (k + 1)) * b ^ (k + 1) := by rw [← pow_succ']

/-- Iterating `aᵐ = z aᵐ⁺¹`: `aᵐ = zᵏ aᵐ⁺ᵏ` for every `k`. -/
private theorem T125_iter_left {a z : R} {m : ℕ} (h : a ^ m = z * a ^ (m + 1)) (k : ℕ) :
    a ^ m = z ^ k * a ^ (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc a ^ m = z ^ k * a ^ (m + k) := ih
        _ = z ^ k * (z * a ^ (m + k + 1)) := by rw [← T125_bump_left h k]
        _ = z ^ k * z * a ^ (m + (k + 1)) := by rw [mul_assoc, ← Nat.add_assoc]
        _ = z ^ (k + 1) * a ^ (m + (k + 1)) := by rw [← pow_succ]

/-- DART `LOG_000125`: *"ring is strongly π-regular ===> ring is π-regular."*

`P45 R` unfolds to `∀ x, ∃ n > 0, ∃ y, xⁿ = xⁿ⁺¹ y` (the descending chain `xR ⊇ x²R ⊇ ⋯`
stabilizes) and `P46 R` to `∀ a, ∃ x, ∃ n > 0, aⁿ x aⁿ = aⁿ` (some positive power of `a` is
von Neumann regular).

**Where the content is.** The implication is *not* a weakening of `P45`'s formula — `P45`'s
`xⁿ = xⁿ⁺¹ y` is one-sided (`xⁿ ∈ xⁿ⁺¹R`) while `P46`'s `aⁿ x aⁿ = aⁿ` is two-sided, and no
amount of iterating the right-handed relation alone produces a factor of `aⁿ` on the *left*.
What makes the proof short is the **two-sided** form of strong π-regularity: given both
`aᴺ = aᴺ⁺¹ b` and `aᴺ = z aᴺ⁺¹` one iterates each `N` times to get `aᴺ = a²ᴺ bᴺ` and
`aᴺ = zᴺ a²ᴺ`, whence `bᴺ` is a von Neumann inverse of `aᴺ`:

  `aᴺ bᴺ aᴺ = (zᴺ a²ᴺ) bᴺ aᴺ = zᴺ (a²ᴺ bᴺ) aᴺ = zᴺ aᴺ aᴺ = zᴺ a²ᴺ = aᴺ`.

This is the classical argument (Azumaya, *Strongly π-regular rings*, J. Fac. Sci. Hokkaido 13
(1954) 34–39) for "strongly π-regular ⟹ π-regular".

**Dependency on Dischinger's theorem.** The left-handed relation `aᴺ = z aᴺ⁺¹` is obtained
here from `P45.symmetric` (`P45 Rᵐᵒᵖ` applied to `MulOpposite.op a`), i.e. from the fact
that strong π-regularity is left/right symmetric — Dischinger's theorem (1976).

**Status: fully proved, no transitive gap.** `P45` is proved (`P45.exists_regular_witness`
    carries Dischinger's hard
step), and so is `T122_azumaya` — Azumaya's
commuting-witness theorem is proved in `DartLean/Slop/Regular/Azumaya.lean`, and independently
    again in
`DartLean/Slop/Regular/AraStableRange.lean`. Mathematically, with only the one-sided
  hypothesis, "strongly π-regular ⟹ π-regular" genuinely
needs either Dischinger's symmetry or Azumaya's lemma. Both are now available. -/
@[dart_ring_theorem]
theorem T125 : P45 R → P46 R := by
  intro h
  have hop : P45 Rᵐᵒᵖ := (P45.symmetric_iff R).mp h
  dsimp [P45, P46] at h hop ⊢
  intro a
  -- Right-handed witness: `aⁿ = aⁿ⁺¹ b`.
  obtain ⟨n, b, hn, hb⟩ := h a
  -- Left-handed witness, via `Rᵐᵒᵖ`: `aᵐ = z aᵐ⁺¹`.
  obtain ⟨m, y, hm, hy⟩ := hop (MulOpposite.op a)
  have hz : a ^ m = y.unop * a ^ (m + 1) := by
    have := congrArg MulOpposite.unop hy
    simpa using this
  -- Move both witnesses to the common exponent `N = m + n`.
  obtain ⟨N, hNpos, hbN, hzN⟩ :
      ∃ N : ℕ, 0 < N ∧ a ^ N = a ^ (N + 1) * b ∧ a ^ N = y.unop * a ^ (N + 1) :=
    ⟨m + n, Nat.add_pos_left hm n, T125_bump_right hb m, T125_bump_left hz n⟩
  have h1 : a ^ N = a ^ (N + N) * b ^ N := T125_iter_right hbN N
  have h2 : a ^ N = y.unop ^ N * a ^ (N + N) := T125_iter_left hzN N
  refine ⟨b ^ N, N, hNpos, ?_⟩
  calc a ^ N * b ^ N * a ^ N
      = y.unop ^ N * a ^ (N + N) * b ^ N * a ^ N := by rw [← h2]
    _ = y.unop ^ N * (a ^ (N + N) * b ^ N) * a ^ N := by simp only [mul_assoc]
    _ = y.unop ^ N * a ^ N * a ^ N := by rw [← h1]
    _ = y.unop ^ N * a ^ (N + N) := by rw [mul_assoc, ← pow_add]
    _ = a ^ N := h2.symm

end DartLean
