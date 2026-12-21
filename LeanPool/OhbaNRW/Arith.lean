/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# The arithmetic of §4 of Noel–Reed–Wu

Integer inequalities used in the final counting argument. Notation: `θ` is `|V| - |C|`,
`s` the number of singletons, `a = s + 1 = k + 1 - b` (`b` the number of non-singleton parts),
`f` the number of frequent colours, `n` the value `|N_B(c*)|`.

* `arith_42`: inequality (4.2), `2θ < k + 1 - b`.
* `arith_413`: Proposition 4.13 in the weak form needed: `γ = k - n ≤ k + 1 - b - 2θ`.
* `arith_412`: the final contradiction (Proposition 4.12 with the bound of Proposition 4.13).
-/

@[expose] public section

namespace OhbaNRW

/-- Inequality (4.2): from `kθ ≤ f(s+1)`, `f ≤ k - s - 1` and `k ≤ 2s + 1` (Corollary 4.8)
follows `2θ ≤ s`. -/
theorem arith_42 {k s θ f : ℤ} (hk0 : 0 < k) (hs : 0 ≤ s)
    (hf : f ≤ k - s - 1) (hk : k ≤ 2 * s + 1) (hsum : k * θ ≤ f * (s + 1)) : 2 * θ ≤ s := by
  by_contra hcon
  have h1 : 0 ≤ (k - s - 1 - f) * (s + 1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (2 * s + 1 - k) * (s + 1) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ k * (2 * θ - s - 1) := mul_nonneg hk0.le (by linarith)
  nlinarith

/-- Proposition 4.13 (weak form, `γ ≤ a - 2θ` with `a = k + 1 - b`): from the double count
`(2k+1)k ≤ (2k+1-θ-f) n + f (k+a)`. -/
theorem arith_413 {k a θ f n : ℤ} (hθ : 1 ≤ θ) (ha : 2 * θ + 1 ≤ a) (hk : k ≤ 2 * a - 1)
    (hf0 : 0 ≤ f) (hf : f ≤ k - a)
    (hsum : (2 * k + 1) * k ≤ (2 * k + 1 - θ - f) * n + f * (k + a)) : k + 2 * θ ≤ n + a := by
  by_contra hcon
  have h1 : 0 ≤ (k - a - f) * (k + a - n) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (k + 1 + a - θ) * (k + 2 * θ - a - 1 - n) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (θ - 1) * (2 * a - 1 - k) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (2 * a - θ) * (a - 2 * θ) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The final contradiction: `x ≥ a - θ` vertices of `X`, each missing at most `k - K` of the
frequent colours, cannot spread their `≥ K` other colours over at most `K + a - 2θ` colours each
available for at most `θ - 1` vertices of `X`. -/
theorem arith_412 {a θ K N x : ℤ} (hθ : 1 ≤ θ) (ha : 2 * θ + 1 ≤ a) (hK : a ≤ K)
    (hx : a - θ ≤ x) (hN : N ≤ K + a - 2 * θ) (hcnt : x * K ≤ N * (θ - 1)) :
    False := by
  have h1 : 0 ≤ (x - (a - θ)) * K := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (K + a - 2 * θ - N) * (θ - 1) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (K - a) * (a - 2 * θ + 1) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (a - 2 * θ) * (a - θ + 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

end OhbaNRW
