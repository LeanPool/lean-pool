/-
Copyright (c) 2026 Sohan Bhat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohan Bhat
-/

module

public import LeanPool.MercaConjectures.Solution
meta import LeanPoolLinters.Challenge

/-!
# Merca divisor congruence challenge statements

The statements, with each proof left as `sorry`. `Solution.lean` proves each statement.

Source: doi:10.3390/axioms11070342
-/

challenge_pair

open scoped ArithmeticFunction.sigma

public section

namespace MercaConjecturesChallenge

open MercaConjectures

/-- The challenge family, identified with the canonical divisor-count definition. -/
abbrev B (r p : ℕ) : Set ℕ := MercaConjectures.B r p

/-- The cubefree predicate used by the challenge statements. -/
abbrev Cubefree (m : ℕ) : Prop := MercaConjectures.Cubefree m

open scoped Classical in
/-- Conjecture 2 of the source is false. The conjecture says that for each odd prime `p`, `B 1 p`
has `p - 1` elements if `p - 1` is cubefree, and `(p - 1) / 2` elements otherwise. The prime
`p = 109` is a counterexample. -/
theorem conjecture2_false :
    ¬ ∀ p : ℕ, p.Prime → Odd p →
      (B 1 p).ncard = if Cubefree (p - 1) then p - 1 else (p - 1) / 2 := by
  simpa [B, Cubefree] using MercaConjectures.conjecture2_false

/-- The corrected form of Conjecture 2. For each odd prime `p`, `B 1 p` has `(p - 1) / 2` elements
if `p ≡ 1 (mod 8)`, and `p - 1` elements otherwise. -/
theorem conjecture2_corrected (p : ℕ) (hp : p.Prime) (hp' : Odd p) :
    (B 1 p).ncard = if p ≡ 1 [MOD 8] then (p - 1) / 2 else p - 1 := by
  simpa [B, Cubefree] using MercaConjectures.conjecture2_corrected p hp hp'

/-- Conjecture 3 of the source is true. For `r = 3, 5, 7` and each odd prime `p`, `B r p` has
`(p - 1) / 2` elements if `p ≡ r (mod 8)`, and `p - 1` elements otherwise. -/
theorem conjecture3 (r : ℕ) (hr : r ∈ ({3, 5, 7} : Set ℕ)) (p : ℕ) (hp : p.Prime) (hp' : Odd p) :
    (B r p).ncard = if p ≡ r [MOD 8] then (p - 1) / 2 else p - 1 := by
  simpa [B, Cubefree] using MercaConjectures.conjecture3 r hr p hp hp'

/-- Conjecture 4 of the source is false for every `r = 1, 3, 5, 7`. The conjecture says that the
union of `B r p` over all odd primes `p` is the set of `n` with `σ₀(8n + r) ≡ 0 (mod 4)`, without
`3` if `r = 3`. -/
theorem conjecture4_false (r : ℕ) (hr : r ∈ ({1, 3, 5, 7} : Set ℕ)) :
    ⋃ p ∈ {p : ℕ | p.Prime ∧ Odd p}, B r p ≠
      {n : ℕ | σ 0 (8 * n + r) ≡ 0 [MOD 4]} \ if r = 3 then {3} else ∅ := by
  simpa [B, Cubefree] using MercaConjectures.conjecture4_false r hr

/-- Conjecture 5 of the source is true. If `n` is not the difference between a triangular number
and a square, then `σ₀(8n + 1) ≡ 0 (mod 4)`. The statement takes `n ≥ 0`, because `8n + 1` is
negative otherwise. -/
theorem conjecture5 (n : ℕ)
    (hn : ¬ ∃ k m : ℕ, (n : ℤ) = (k * (k + 1) / 2 : ℕ) - (m : ℤ) ^ 2) :
    σ 0 (8 * n + 1) ≡ 0 [MOD 4] := by
  simpa [B, Cubefree] using MercaConjectures.conjecture5 n hn

end MercaConjecturesChallenge

end
