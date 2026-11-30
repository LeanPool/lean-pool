/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.DirectedDivision

/-!
# Decay of the upward-rounded Taylor terms

Source: `literature/source/verify_template.py`, lines 12–13 and 56–65;
DAG node `R01_TaylorUpperDecay`.

The independent checker uses scale `2 ^ 960` and a reduced argument strictly below
`2 ^ (-20)`. This statement bounds its unguarded upper-term recurrence through index 48.
The existing directed-division module also imports the program definitions used here.
The first stopping index and agreement with the guarded loop are separate obligations
in `R01_ReducedTaylorLoop`; neither is assumed in this statement.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- The upper Taylor terms lose at least twenty binary places per step through index 48.

Source: `literature/source/verify_template.py`, lines 12–13 and 56–65;
DAG `R01_TaylorUpperDecay`. The checker supplies the initial value and recurrence;
the following bounded induction supplies the iteration bound used to totalize its loop.
All exponents below are natural numbers, so subtraction is truncated at zero.

Proof. Fix the positive natural magnitude `a`, positive integer denominator `d`, and
integer sequence `q` with the stated initial value and recurrence. Prove by induction
on `k` that `k ≤ 48` implies `q k ≤ (2 : ℤ) ^ (960 - 20 * k)`.
At zero, the initial condition and the definitions of `scale` and `bits` give equality.

For the successor case assume `k + 1 ≤ 48`. Then `k ≤ 47`, so the induction
hypothesis applies and `20 * k ≤ 940`. Put `h = 940 - 20 * k` in the naturals.
Because of this bound, `h + 20 * k = 940`, hence
`960 - 20 * k = h + 20` and `960 - 20 * (k + 1) = h`.
Put `K = (2 : ℤ) ^ h`, which is positive, including when `h = 0`.
The power-addition identity rewrites the inductive cap as `q k ≤ K * 2 ^ 20`.

Write `A = (a : ℤ)` and `m = ((k + 1 : ℕ) : ℤ)`. We have `A ≥ 0` and `m ≥ 1`.
Multiplying the inductive cap by `A`, then multiplying the strict reduction hypothesis
by positive `K`, gives
`q k * A ≤ K * (2 ^ 20 * A) < K * d ≤ (K * d) * m = K * (d * m)`.
The last inequality uses `K * d ≥ 0` and `m ≥ 1`. Also `d * m > 0`.
Apply the second conjunct of `directedDivision_correct.thresholds` with numerator
`q k * A`, denominator `d * m`, and threshold `K`: the resulting equivalence is
`ceilDiv (q k * A) (d * m) ≤ K ↔ q k * A ≤ K * (d * m)`.
The preceding strict inequality implies its weak right-hand side. The recurrence
identifies the ceiling with `q (k + 1)`, and the exponent identity identifies `K`
with the required successor cap. This completes the bounded induction.

Finally specialize the cap to `k = 48`: `960 - 20 * 48 = 0` and `2 ^ 0 = 1`.
This proves the second conclusion without asserting a bound beyond index 48.

Edge cases: at `k = 47` the successor threshold is exactly `K = 1`, so upward
rounding gives a weak bound by one. An early value `q k = 1` is allowed, and no
strict decrease is asserted. The excluded case `a = 0` belongs to the evaluator's
zero branch. All recurrence denominators are positive. The proof does not need a
separate positivity invariant for `q`: it never multiplies an inequality by `q k`.
-/
theorem taylorUpperDecay (a : ℕ) (ha : 0 < a) (d : ℤ) (hd : 0 < d)
    (hreduce : (2 : ℤ) ^ (20 : ℕ) * (a : ℤ) < d) (q : ℕ → ℤ)
    (hq_zero : q 0 = scale)
    (hq_succ : ∀ j : ℕ,
      q (j + 1) = ceilDiv (q j * (a : ℤ)) (d * ((j + 1 : ℕ) : ℤ))) :
    (∀ k : ℕ, k ≤ 48 → q k ≤ (2 : ℤ) ^ (960 - 20 * k)) ∧ q 48 ≤ 1 := by
  have hcap : ∀ k : ℕ, k ≤ 48 → q k ≤ (2 : ℤ) ^ (960 - 20 * k) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [hq_zero, scale, bits, Nat.mul_zero, Nat.sub_zero, le_refl]
    | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hexp : 960 - 20 * k = (960 - 20 * (k + 1)) + 20 := by omega
        have hpow : 0 < (2 : ℤ) ^ (960 - 20 * (k + 1)) := pow_pos (by decide) _
        have ha' : 0 ≤ (a : ℤ) := by exact_mod_cast ha.le
        have hm : 1 ≤ ((k + 1 : ℕ) : ℤ) := by omega
        have hden : 0 < d * ((k + 1 : ℕ) : ℤ) := mul_pos hd (by omega)
        rw [hq_succ]
        apply (directedDivision_correct.thresholds _ _ _ hden).2.mpr
        calc
          q k * (a : ℤ) ≤ (2 : ℤ) ^ (960 - 20 * k) * (a : ℤ) :=
            mul_le_mul_of_nonneg_right hprev ha'
          _ = (2 : ℤ) ^ (960 - 20 * (k + 1)) * ((2 : ℤ) ^ 20 * (a : ℤ)) := by
            rw [hexp, pow_add, mul_assoc]
          _ ≤ (2 : ℤ) ^ (960 - 20 * (k + 1)) * d :=
            (mul_lt_mul_of_pos_left hreduce hpow).le
          _ ≤ ((2 : ℤ) ^ (960 - 20 * (k + 1)) * d) * ((k + 1 : ℕ) : ℤ) :=
            le_mul_of_one_le_right (mul_nonneg hpow.le hd.le) hm
          _ = (2 : ℤ) ^ (960 - 20 * (k + 1)) * (d * ((k + 1 : ℕ) : ℤ)) :=
            mul_assoc _ _ _
  exact ⟨hcap, by simpa using hcap 48 (by decide)⟩

end Hilbert16.Certificate.IntervalProgram
