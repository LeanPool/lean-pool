/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact agreement of the guarded Taylor iteration

Source: `literature/source/verify_template.py`, lines 60–70;
DAG node `R01_GuardedTaylorAgreement`.

The existing evaluator performs 48 guarded updates. This statement identifies every
intermediate state with the unguarded recurrence at the smaller of the iteration count
and the first stopping index. It also identifies the returned interval when the first
stop is at most 48. The stopping bound and exponential enclosure belong to the parent
node `R01_ReducedTaylorLoop`; neither is assumed or asserted here without its hypotheses.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

open scoped BigOperators

/-- The guarded Taylor iteration agrees exactly with the first halted recurrence state.

Source: `literature/source/verify_template.py`, lines 60–70;
DAG `R01_GuardedTaylorAgreement`.

The sequences `p` and `q` have the initial values and raw update equations of the
existing program. The local functions `L` and `U` are inclusive partial sums, so
`L j` and `U j` include the terms of index `j`. The two stopping hypotheses say
that `k` is the first index with upper term at most one. There is no positivity
hypothesis on `a` or `d`, and the all-iteration equality does not require `k ≤ 48`.

Proof, following the six steps of the DAG node:

1. The singleton range gives `L 0 = p 0 = scale` and `U 0 = q 0 = scale`.
Splitting off the last summand gives `L (j + 1) = L j + p (j + 1)` and
`U (j + 1) = U j + q (j + 1)`. These are finite integer sum identities,
provided by `Finset.sum_range_one` and `Finset.sum_range_succ`.

2. Write `A j` for the tuple with fields `(j, p j, q j, L j, U j)`. Induct on
the number `m` of guarded updates to prove that the state is `A (min m k)`.
At zero, `taylorIterate` is `taylorInitial`, whose five fields are
`(0, scale, scale, scale, scale)`. Step 1 and `min 0 k = 0` give the claim.

3. For the successor case, first suppose `m < k`. The induction hypothesis
identifies the current state with `A m`. The first-stop hypothesis gives
`1 < q m`, so the freezing branch of `taylorStep` is not selected. The counter
becomes `m + 1`; the two recurrence hypotheses identify the new terms with
`p (m + 1)` and `q (m + 1)`. The sums add these new terms, so step 1 identifies
them with `L (m + 1)` and `U (m + 1)`. Since `m + 1 ≤ k`, the resulting tuple
is `A (min (m + 1) k)`. This includes the update that enters index `k`.

4. Otherwise `k ≤ m`, so both `min m k` and `min (m + 1) k` equal `k`.
The current state is `A k` and `q k ≤ 1`; the freezing branch returns that
entire state unchanged. This proves the successor equality and completes
the induction. No assertion about the unguarded recurrence after `k` is needed.

5. Under the additional bound `k ≤ 48`, specialize to `m = 48` and use
`min 48 k = k`. Unfolding `reducedTaylorState` gives the tuple `A k`.
Unfolding `reducedTaylorInterval` then gives `(L k, U k + 1)`. The single
extra upper unit is added after the iteration, not in either accumulated sum.

6. On the positive-denominator inputs used by the source checker, its while
loop starts at `A 0`, executes the update of step 3 for every index below `k`,
and exits at `A k`. Line 70 adds exactly the upper unit in step 5. Step 4
explains why padding to 48 guarded updates preserves that first halted state.
For arbitrary `d`, the theorem concerns the same total Lean division operations
on both sides; it does not assert Python semantics for zero or negative divisors.

Edge cases: zero iteration returns the initial state. At `m = k` and afterwards,
all five fields are frozen, including the counter and both sums. The stopped upper
term need only be at most one, not equal to one. The case `a = 0` is allowed in
this raw statement, although `expAt` handles zero separately. No division is
cancelled and no denominator is assumed nonzero. When `k < 48`, the stopped
partial sums must not be replaced by the unguarded sums at index 48.
-/
theorem guardedTaylorAgreement (a : ℕ) (d : ℤ) (p q : ℕ → ℤ)
    (hp_zero : p 0 = scale) (hq_zero : q 0 = scale)
    (hp_succ : ∀ j : ℕ,
      p (j + 1) = p j * (a : ℤ) / (d * ((j + 1 : ℕ) : ℤ)))
    (hq_succ : ∀ j : ℕ,
      q (j + 1) = ceilDiv (q j * (a : ℤ)) (d * ((j + 1 : ℕ) : ℤ)))
    (k : ℕ) (hk : q k ≤ 1) (hfirst : ∀ j : ℕ, j < k → 1 < q j) :
    let L : ℕ → ℤ := fun j ↦ ∑ i ∈ Finset.range (j + 1), p i
    let U : ℕ → ℤ := fun j ↦ ∑ i ∈ Finset.range (j + 1), q i
    (∀ m : ℕ, taylorIterate a d m =
      ⟨min m k, p (min m k), q (min m k), L (min m k), U (min m k)⟩) ∧
    (k ≤ 48 →
      reducedTaylorState a d = ⟨k, p k, q k, L k, U k⟩ ∧
      reducedTaylorInterval a d = (L k, U k + 1)) := by
  dsimp only
  have hstate : ∀ m : ℕ, taylorIterate a d m =
      ⟨min m k, p (min m k), q (min m k),
        ∑ i ∈ Finset.range (min m k + 1), p i,
        ∑ i ∈ Finset.range (min m k + 1), q i⟩ := by
    intro m
    induction m with
    | zero =>
        simp [taylorIterate, taylorInitial, hp_zero, hq_zero]
    | succ m ih =>
        by_cases hm : m < k
        · have hm' : m + 1 ≤ k := Nat.succ_le_of_lt hm
          simp only [taylorIterate, ih, Nat.min_eq_left (Nat.le_of_lt hm),
            Nat.min_eq_left hm']
          simp only [taylorStep, not_le.mpr (hfirst m hm), ↓reduceIte,
            ← hp_succ m, ← hq_succ m, Finset.sum_range_succ]
        · have hm' : k ≤ m := Nat.le_of_not_gt hm
          have hsucc : k ≤ m + 1 := hm'.trans (Nat.le_succ m)
          simp only [taylorIterate, ih, Nat.min_eq_right hm',
            Nat.min_eq_right hsucc, taylorStep, hk, ↓reduceIte]
  refine ⟨hstate, ?_⟩
  intro hk48
  have hfinal := hstate 48
  rw [Nat.min_eq_right hk48] at hfinal
  change reducedTaylorState a d = _ at hfinal
  exact ⟨hfinal, by simp only [reducedTaylorInterval, hfinal]⟩

end Hilbert16.Certificate.IntervalProgram
