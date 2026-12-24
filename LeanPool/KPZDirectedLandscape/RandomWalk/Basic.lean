/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

/-!
# Simple random walk on ℤ: positions, probabilities, bridges

A walk of length `m` is a word `e : Fin m → Bool` of steps, `true` meaning `+1` and
`false` meaning `-1`. All `2^m` words are equally likely, which is simple random walk
started at `0`. A bridge of length `m` is a word whose walk returns to `0` at time `m`;
the uniform average over bridges is simple random walk conditioned to be at `0` at time `m`.

All definitions are exposed, so importing modules can unfold them.

Origin: Run 084 (proposal), Run 087 (semantics review and the author's decisions).
-/

@[expose] public section

noncomputable section

namespace RandomWalk

/-- The position after `i` steps, `S_e(i) = ∑_{j < i} s_j`, where the step `s_j` is `+1` if
`e j` is `true` and `-1` otherwise. So `S_e(0) = 0`, and `S_e(i) = S_e(m)` for `i ≥ m`. -/
def walkPosition {m : ℕ} (e : Fin m → Bool) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i), (if e j then (1 : ℤ) else -1)

/-- `p_m(z)`: the probability that simple random walk is at `z` after `m` steps, that is
`2^{-m}` times the number of words of length `m` with `S_e(m) = z`. It is `1_{z = 0}` for
`m = 0`, and `0` unless `|z| ≤ m` and `z ≡ m (mod 2)`. -/
def walkProbability (m : ℕ) (z : ℤ) : ℝ :=
  ((Finset.univ.filter (fun e : Fin m → Bool => walkPosition e m = z)).card : ℝ) /
    (2 : ℝ) ^ m

/-- The bridges of length `m`: the words of length `m` whose walk returns to `0` at time
`m`. The set is nonempty exactly when `m` is even. -/
def walkBridges (m : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun e => walkPosition e m = 0)

/-- The visit-probability product formula
`p_{i_1}(z_1) ∏_{j=2}^{k} p_{i_j - i_{j-1}}(z_j - z_{j-1}) p_{m - i_k}(-z_k) / p_m(0)`
(for `k = 0`, `p_m(0) / p_m(0)`). When `m` is even and `0 ≤ i_1 ≤ ⋯ ≤ i_k ≤ m`, it is the
probability that a uniformly chosen bridge of length `m` is at `z_j` at time `i_j` for every
`j`. Outside that range the value has no meaning: for decreasing times the truncated
subtraction of natural numbers replaces a negative gap by `0`, and for odd `m` the
denominator is `0`. -/
def walkVisitProbability (m k : ℕ) (i : Fin k → ℕ) (z : Fin k → ℤ) : ℝ :=
  let times : Fin (k + 2) → ℕ := Fin.cons 0 (Fin.snoc i m)
  let sites : Fin (k + 2) → ℤ := Fin.cons 0 (Fin.snoc z 0)
  (∏ j : Fin (k + 1), walkProbability (times j.succ - times j.castSucc)
    (sites j.succ - sites j.castSucc)) / walkProbability m 0

end RandomWalk

end

end
