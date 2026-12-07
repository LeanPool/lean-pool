/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Statements

/-!
# Definitions for the correlated joining (Kamae 1973, Lemma 3.1)

Finite-block objects for the proof of Lemma 3.1 of T. Kamae, *Subsequences of normal
sequences*, Israel J. Math. 16 (1973), p. 136, in the form that avoids infinite-past
conditional expectations:

* the order-`m` finite predictor `q_m(v) = μ_{m+1}(v true) / μ_m(v)` of a binary block family;
* the maximal coupling `K_q` of a letter law `P` with `Bernoulli q` on `Fin b × Bool`, which puts
  mass `min (P aStar) q` on `(aStar, true)`;
* the shift-register update of an `m`-block state;
* the coupled order-`m` Markov output law `ν^(m)`: start in a state `v` with probability
  `μ_m(v)`, emit `(a, y)` with probability `K_{q_m(v)}(a, y)`, move to the shifted state.

The theorems about these objects (probability, consistency, shift invariance, the two
marginals and the same-time correlation gap) are in separate modules.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

/-- The order-`m` finite predictor of a binary block family: the conditional probability that
the next symbol is `true` given the last `m` symbols `v`, and `0` on a zero-mass block. -/
noncomputable def predictor (μ : BlockFamily Bool) (m : ℕ) (v : Fin m → Bool) : ℝ :=
  if μ.law m v = 0 then 0 else μ.law (m + 1) (Fin.snoc v true) / μ.law m v

/-- The maximal coupling of the letter law `P` with `Bernoulli q`, built around the letter
`aStar`: mass `min p q` on `(aStar, true)`, `p - min p q` on `(aStar, false)`, and the other
letters share the remaining mass in proportion to `P`, where `p = P.prob aStar`. -/
noncomputable def maxCoupling {b : ℕ} (P : LetterDistribution b) (aStar : Fin b) (q : ℝ) :
    Fin b × Bool → ℝ := fun z =>
  if z.1 = aStar then
    (if z.2 then min (P.prob aStar) q else P.prob aStar - min (P.prob aStar) q)
  else
    P.prob z.1 *
      (if z.2 then q - min (P.prob aStar) q
       else 1 - P.prob aStar - q + min (P.prob aStar) q) / (1 - P.prob aStar)

/-- Shift-register update of an `m`-block state: drop the first symbol, append `y`. -/
def shiftState {m : ℕ} (v : Fin m → Bool) (y : Bool) : Fin m → Bool :=
  Fin.tail (Fin.snoc v y : Fin (m + 1) → Bool)

/-- Probability that the coupled chain started in state `v` emits the word `z`. -/
noncomputable def coupledPathWeight {b : ℕ} (P : LetterDistribution b) (aStar : Fin b)
    (μ : BlockFamily Bool) (m : ℕ) :
    (n : ℕ) → (Fin m → Bool) → (Fin n → Fin b × Bool) → ℝ
  | 0, _, _ => 1
  | n + 1, v, z =>
      maxCoupling P aStar (predictor μ m v) (z 0) *
        coupledPathWeight P aStar μ m n (shiftState v (z 0).2) (Fin.tail z)

/-- The `n`-block law of the coupled order-`m` Markov approximation `ν^(m)`: the initial
state has law `μ_m`. -/
noncomputable def approximantLaw {b : ℕ} (P : LetterDistribution b) (aStar : Fin b)
    (μ : BlockFamily Bool) (m n : ℕ) (z : Fin n → Fin b × Bool) : ℝ :=
  ∑ v : Fin m → Bool, μ.law m v * coupledPathWeight P aStar μ m n v z

end Agafonov.Kamae1973
