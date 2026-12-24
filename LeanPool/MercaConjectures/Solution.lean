/-
Copyright (c) 2026 Sohan Bhat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohan Bhat
-/

module

public import LeanPool.MercaConjectures.Merca
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Four conjectures of Merca on the number of divisors modulo 4

The statements of `Challenge.lean`, proved from `Merca.lean`.

Source: M. Merca, *Families of Ramanujan-Type Congruences Modulo 4 for the Number of Divisors*,
Axioms 11 (2022), no. 7, 342, <https://doi.org/10.3390/axioms11070342>
-/

@[expose] public section

open scoped ArithmeticFunction.sigma

namespace MercaConjectures

/-- Definition 1 of the source. For an odd prime `p`, `B r p` is the set of nonnegative integers
`β < p²` such that `σ₀(8(p²n + β) + r) ≡ 0 (mod 4)` for all nonnegative integers `n`. -/
def B (r p : ℕ) : Set ℕ :=
  {β | β < p ^ 2 ∧ ∀ n : ℕ, σ 0 (8 * (p ^ 2 * n + β) + r) ≡ 0 [MOD 4]}

/-- A number is cubefree if the cube of no prime divides the number. -/
def Cubefree (m : ℕ) : Prop := ∀ q : ℕ, q.Prime → ¬ q ^ 3 ∣ m

/-- Both definitions of `B` agree. -/
theorem B_eq (r p : ℕ) : B r p = Merca.B r p := by
  ext β; simp [B, Merca.B, ArithmeticFunction.sigma_zero_apply, Nat.modEq_zero_iff_dvd]

theorem odd_ne {p : ℕ} (h : Odd p) : p ≠ 2 := by rintro rfl; exact absurd h (by decide)

theorem ncard_all {r p : ℕ} (hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) (hp : p.Prime) (h : Odd p) :
    (B r p).ncard = if p ≡ r [MOD 8] then (p - 1) / 2 else p - 1 := by
  rw [B_eq, Merca.ncard_B hp (odd_ne h) hr]
  have : p % 8 = r ↔ p ≡ r [MOD 8] := by unfold Nat.ModEq; omega
  simp only [this]

open scoped Classical in
/-- Conjecture 2 of the source is false. The conjecture says that for each odd prime `p`, `B 1 p`
has `p - 1` elements if `p - 1` is cubefree, and `(p - 1) / 2` elements otherwise. The prime
`p = 109` is a counterexample. -/
theorem conjecture2_false :
    ¬ ∀ p : ℕ, p.Prime → Odd p →
      (B 1 p).ncard = if Cubefree (p - 1) then p - 1 else (p - 1) / 2 := by
  intro h
  have hp : Nat.Prime 109 := by norm_num
  have h1 := h 109 hp (by decide)
  rw [ncard_all (Or.inl rfl) hp (by decide)] at h1
  have hc : ¬ Cubefree (109 - 1) := fun hh ↦ hh 3 (by norm_num) (by norm_num)
  rw [ite_eq_right hc, ite_eq_right (by decide)] at h1
  norm_num at h1

/-- The corrected form of Conjecture 2. For each odd prime `p`, `B 1 p` has `(p - 1) / 2` elements
if `p ≡ 1 (mod 8)`, and `p - 1` elements otherwise. -/
theorem conjecture2_corrected (p : ℕ) (hp : p.Prime) (hp' : Odd p) :
    (B 1 p).ncard = if p ≡ 1 [MOD 8] then (p - 1) / 2 else p - 1 := by
  exact ncard_all (Or.inl rfl) hp hp'

/-- Conjecture 3 of the source is true. For `r = 3, 5, 7` and each odd prime `p`, `B r p` has
`(p - 1) / 2` elements if `p ≡ r (mod 8)`, and `p - 1` elements otherwise. -/
theorem conjecture3 (r : ℕ) (hr : r ∈ ({3, 5, 7} : Set ℕ)) (p : ℕ) (hp : p.Prime) (hp' : Odd p) :
    (B r p).ncard = if p ≡ r [MOD 8] then (p - 1) / 2 else p - 1 := by
  exact ncard_all (Or.inr (by simpa using hr)) hp hp'

/-- Conjecture 4 of the source is false for every `r = 1, 3, 5, 7`. The conjecture says that the
union of `B r p` over all odd primes `p` is the set of `n` with `σ₀(8n + r) ≡ 0 (mod 4)`, without
`3` if `r = 3`. -/
theorem conjecture4_false (r : ℕ) (hr : r ∈ ({1, 3, 5, 7} : Set ℕ)) :
    ⋃ p ∈ {p : ℕ | p.Prime ∧ Odd p}, B r p ≠
      {n : ℕ | σ 0 (8 * n + r) ≡ 0 [MOD 4]} \ if r = 3 then {3} else ∅ := by
  have key : ∀ n, (8 * n + r).divisors.card = 4 → (∀ p : ℕ, p.Prime → n ∉ Merca.B r p) →
      (r = 3 → n ≠ 3) → ⋃ p ∈ {p : ℕ | p.Prime ∧ Odd p}, B r p ≠
      {n : ℕ | σ 0 (8 * n + r) ≡ 0 [MOD 4]} \ if r = 3 then {3} else ∅ := by
    intro n h4 hn h3 heq
    have hmem : n ∈ {n : ℕ | σ 0 (8 * n + r) ≡ 0 [MOD 4]} \ if r = 3 then {3} else ∅ := by
      refine ⟨by simp [ArithmeticFunction.sigma_zero_apply, h4, Nat.ModEq], ?_⟩
      split_ifs with h
      · simpa using h3 h
      · simp
    rw [← heq] at hmem
    simp only [Set.mem_iUnion, B_eq] at hmem
    obtain ⟨p, hp, hb⟩ := hmem
    exact hn p hp.1 hb
  obtain ⟨a, b, c, d⟩ := Merca.conjecture4_false
  rcases hr with rfl | rfl | rfl | rfl
  · exact key 614 a.1 a.2 (by norm_num)
  · exact key 166 b.1 b.2 (by norm_num)
  · exact key 15 c.1 c.2 (by norm_num)
  · exact key 42 d.1 d.2 (by norm_num)

/-- Conjecture 5 of the source is true. If `n` is not the difference between a triangular number
and a square, then `σ₀(8n + 1) ≡ 0 (mod 4)`. The statement takes `n ≥ 0`, because `8n + 1` is
negative otherwise. -/
theorem conjecture5 (n : ℕ)
    (hn : ¬ ∃ k m : ℕ, (n : ℤ) = (k * (k + 1) / 2 : ℕ) - (m : ℤ) ^ 2) :
    σ 0 (8 * n + 1) ≡ 0 [MOD 4] := by
  rw [ArithmeticFunction.sigma_zero_apply, Nat.modEq_zero_iff_dvd]
  refine Merca.conjecture5 n fun ⟨k, m, h⟩ ↦ hn ⟨k, m, ?_⟩
  rw [← h]; push_cast; ring

end MercaConjectures
