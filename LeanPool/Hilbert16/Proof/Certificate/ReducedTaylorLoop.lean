/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import Mathlib.Analysis.Complex.Exponential
public import LeanPool.Hilbert16.Proof.Certificate.BinaryRangeReduction
public import LeanPool.Hilbert16.Proof.Certificate.TaylorTermInvariants
public import LeanPool.Hilbert16.Proof.Certificate.TaylorUpperDecay
public import LeanPool.Hilbert16.Proof.Certificate.GuardedTaylorAgreement

/-!
# The reduced Taylor loop of the independent certificate checker

Source: `literature/source/verify_template.py`, lines 56–70; DAG `R01_ReducedTaylorLoop`.
The manuscript's integer Taylor/reciprocal/squaring route appears in
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.1, lines 392–396.

The statement uses the existing 960-bit program and its actual reduction below `2 ^ (-20)`.
Its unguarded integer term sequences are explicit local primitive recursions. In particular,
no sequence, numerical enclosure, stopping observation or correctness assumption is supplied
by the caller. All inclusive partial sums use `Finset.range (k + 1)`.

The four program-specific proof dependencies are not yet stated: `R01_BinaryRangeReduction`,
`R01_TaylorTermInvariants`, `R01_TaylorUpperDecay` and `R01_GuardedTaylorAgreement`.
The imported exponential module supplies the two stated Mathlib proof leaves
`Real.sum_le_exp_of_nonneg` and `Real.exp_bound'`.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

open scoped BigOperators

/-- The reduced integer Taylor loop has a first stop by 48 updates and encloses the exponential.

Source: `literature/source/verify_template.py`, lines 56–70; DAG `R01_ReducedTaylorLoop`.
Only the source's positive-magnitude hypothesis is assumed. The local sequences `p` and `q`
are the lower and upper terms without the stopping guard. The local functions `L`, `U` and
`P` are the inclusive integer lower sum, integer upper sum and exact real Taylor sum.
The stopping statement relates the actual guarded program to these explicit sequences.

Proof, following the eight steps of the DAG node:

1. Put `b = Nat.size a`. By `Nat.lt_size_self`, `a < 2 ^ b`. If `b ≤ 940`, the
reduction exponent is zero, so `a < 2 ^ 940` and `2 ^ 20 * a < 2 ^ 960 = d`.
If `940 < b`, the reduction exponent is `b - 940` and `d = 2 ^ (b + 20)`;
multiplying `a < 2 ^ b` by `2 ^ 20` gives the same strict integer inequality.
In both cases `d > 0`, so `0 < t < 2 ^ (-20) < 1`. This is
`R01_BinaryRangeReduction`. Every denominator `d * (j + 1)` is positive.

2. The local primitive recursions have initial terms `p 0 = q 0 = scale` and exactly
the two source update equations. Put `A j = scale * t ^ j / j!` in real arithmetic.
At zero the term enclosures are equalities. The factorial and power recurrences give
`A (j + 1) = A j * a / (d * (j + 1))`. Multiply the inductive enclosure by this
positive multiplier and apply directed downward and upward division to obtain the
next enclosure. The lower numerator is nonnegative, so its quotient is nonnegative.
The upper numerator is positive, so its upward quotient is at least one. Summing the
term bounds gives `L j ≤ scale * P j ≤ U j`. All lower terms are nonnegative and
the constant term is `scale`, so `scale ≤ L j`; termwise comparison also gives
`L j ≤ U j`. These are `R01_TaylorTermInvariants`.

3. For `j < 48`, put `h = 940 - 20 * j`. Since `j ≤ 47`, natural subtraction gives
`960 - 20 * j = h + 20` and `960 - 20 * (j + 1) = h`. If `q j ≤ 2 ^ (h + 20)`, then
`q j * a ≤ 2 ^ h * (2 ^ 20 * a) < 2 ^ h * d ≤ 2 ^ h * d * (j + 1)`.
The exact ceiling threshold for the positive denominator `d * (j + 1)` yields
`q (j + 1) ≤ 2 ^ h`. The initial cap is equality, so induction proves the cap through
index 48, where it reads `q 48 ≤ 1`. This is `R01_TaylorUpperDecay`; it uses no
execution result or strict-decrease assumption.

4. Choose the least natural index `k` with `q k ≤ 1`, which exists because 48 is a
witness. Then `k ≤ 48`, while `q 0 = 2 ^ 960 > 1` gives `1 ≤ k`. Minimality gives
`1 < q j` for every `j < k`; the term invariant `1 ≤ q k` gives `q k = 1`.

5. Induct on the number `m` of guarded updates. Before index `k`, the guard holds,
the counter increases and the source assignments give the next terms and partial sums.
At and after `k`, the guard fails and all five fields remain fixed. Thus the actual
state is the unguarded tuple at `min m k`, as in `R01_GuardedTaylorAgreement`.
At `m = 48` this is the first halted tuple at `k`, and the returned interval is
`(L k, U k + 1)`. When `k < 48` it is not the unguarded tuple at index 48.

6. Apply `Real.sum_le_exp_of_nonneg` with `n = k + 1` to get `P k ≤ exp t`.
Apply `Real.exp_bound'` at the same positive index, using `0 ≤ t ≤ 1`, to get
`exp t ≤ P k + t ^ (k + 1) * (k + 2) / ((k + 1)! * (k + 1))`.

7. After multiplying this remainder by `scale`, the factorial and power identities
rewrite it as `A k * t * (k + 2) / (k + 1) ^ 2`. We have `0 ≤ A k ≤ q k = 1`.
Also `(k + 2) / (k + 1) ^ 2 ≤ 2`, since the positive-denominator comparison reduces
to `0 ≤ 2 * k ^ 2 + 3 * k`. Hence the scaled exact tail is nonnegative and at most
`2 * A k * t ≤ 2 * t < 2 ^ (-19) < 1`. This proves the same one-unit allowance as
the source comment's sharper geometric-tail bound; the algorithm is unchanged.

8. Combine `L k ≤ scale * P k ≤ U k` with the analytic bounds and the strict tail
bound to obtain `L k ≤ scale * exp t < U k + 1`. Divide by the positive scale,
and weaken the upper inequality to obtain the closed enclosure. The integer sum
inequalities give an ordered output with lower endpoint at least `scale`.

Edge cases: `a = 0` is excluded and handled by `expAt` before this loop. At `a = 2 ^ 940`
the digit count is 941 and the reduction exponent is one. A lower term may be zero,
while the lower sum remains at least `scale`. The final exponent in the cap is zero
at index 48; the cap is only asserted through that index. Early stopping freezes the
upper sum even though the unguarded recurrence would continue to add positive terms.
The one-unit allowance is added once after halting, and the sum in the tail includes
the term of index `k`.
-/
theorem reducedTaylorLoop_correct (a : ℕ) (ha : 0 < a) :
    let d : ℤ := reductionDenominator a
    let t : ℝ := (a : ℝ) / (d : ℝ)
    let p : ℕ → ℤ := Nat.rec scale
      (fun j prev ↦ prev * (a : ℤ) / (d * ((j + 1 : ℕ) : ℤ)))
    let q : ℕ → ℤ := Nat.rec scale
      (fun j prev ↦ ceilDiv (prev * (a : ℤ)) (d * ((j + 1 : ℕ) : ℤ)))
    let L : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.range (k + 1), p j
    let U : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.range (k + 1), q j
    let P : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)
    0 < d ∧
    0 < t ∧ t < (2 : ℝ) ^ (-20 : ℤ) ∧
    (∀ j : ℕ, 0 < d * ((j + 1 : ℕ) : ℤ)) ∧
    (∀ j : ℕ,
      0 ≤ p j ∧
      (Int.cast (p j) : ℝ) ≤ (scale : ℝ) * t ^ j / (j.factorial : ℝ) ∧
      (scale : ℝ) * t ^ j / (j.factorial : ℝ) ≤ Int.cast (q j) ∧
      1 ≤ q j ∧ scale ≤ L j ∧ L j ≤ U j ∧
      (Int.cast (L j) : ℝ) ≤ (scale : ℝ) * P j ∧ (scale : ℝ) * P j ≤ (Int.cast (U j) : ℝ)) ∧
    (∀ j : ℕ, j ≤ 48 → q j ≤ (2 : ℤ) ^ (960 - 20 * j)) ∧
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 48 ∧ q k = 1 ∧ (∀ j : ℕ, j < k → 1 < q j) ∧
      (∀ m : ℕ, taylorIterate a d m =
        ⟨min m k, p (min m k), q (min m k), L (min m k), U (min m k)⟩) ∧
      reducedTaylorState a d = ⟨k, p k, q k, L k, U k⟩ ∧
      reducedTaylorInterval a d = (L k, U k + 1) ∧
      (Int.cast (L k) : ℝ) / (scale : ℝ) ≤ Real.exp t ∧
      Real.exp t ≤ ((Int.cast (U k) : ℝ) + 1) / (scale : ℝ) ∧
      0 ≤ (scale : ℝ) * (Real.exp t - P k) ∧
      (scale : ℝ) * (Real.exp t - P k) < 1) ∧
    scale ≤ (reducedTaylorInterval a d).1 ∧
    (reducedTaylorInterval a d).Ordered ∧
    (reducedTaylorInterval a d).Encloses (Real.exp t) := by
  classical
  dsimp only
  let d : ℤ := reductionDenominator a
  let t : ℝ := (a : ℝ) / (d : ℝ)
  let p : ℕ → ℤ := Nat.rec scale
    (fun j prev ↦ prev * (a : ℤ) / (d * ((j + 1 : ℕ) : ℤ)))
  let q : ℕ → ℤ := Nat.rec scale
    (fun j prev ↦ ceilDiv (prev * (a : ℤ)) (d * ((j + 1 : ℕ) : ℤ)))
  let L : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.range (k + 1), p j
  let U : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.range (k + 1), q j
  let P : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)
  have hp0 : p 0 = scale := rfl
  have hq0 : q 0 = scale := rfl
  have hp : ∀ j : ℕ, p (j + 1) = p j * (a : ℤ) / (d * ((j + 1 : ℕ) : ℤ)) :=
    fun _ ↦ rfl
  have hq : ∀ j : ℕ,
      q (j + 1) = ceilDiv (q j * (a : ℤ)) (d * ((j + 1 : ℕ) : ℤ)) := fun _ ↦ rfl
  obtain ⟨hd, hreduce, ht, ht_small, hsmall_one⟩ := binaryRangeReduction_correct a ha
  obtain ⟨hdenom, hinv⟩ := taylorTermInvariants a d ha hd p q hp0 hq0 hp hq
  obtain ⟨hcap, h48⟩ := taylorUpperDecay a ha d hd hreduce q hq0 hq
  have hex : ∃ k : ℕ, q k ≤ 1 := ⟨48, h48⟩
  let stop : ℕ → Prop := fun j ↦ q j ≤ 1
  let stopDec : DecidablePred stop := fun j ↦ Classical.propDecidable (q j ≤ 1)
  let k : ℕ := @Nat.find stop stopDec hex
  have hstop : q k ≤ 1 := @Nat.find_spec stop stopDec hex
  have hk48 : k ≤ 48 := @Nat.find_min' stop stopDec hex 48 h48
  have hfirst : ∀ j : ℕ, j < k → 1 < q j := by
    intro j hj
    exact lt_of_not_ge (@Nat.find_min stop stopDec hex j hj)
  have hscale_one : (1 : ℤ) < scale := by
    exact one_lt_pow₀ (by decide : (1 : ℤ) < 2) (by decide : bits ≠ 0)
  have hscale : (0 : ℝ) < (scale : ℝ) := by
    exact_mod_cast (lt_trans (by decide : (0 : ℤ) < 1) hscale_one)
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, hq0] at hstop
    exact (not_le_of_gt hscale_one) hstop
  have hqk : q k = 1 := le_antisymm hstop (hinv k).2.2.2.1
  obtain ⟨hiter, hfinal⟩ := guardedTaylorAgreement a d p q hp0 hq0 hp hq k hstop hfirst
  obtain ⟨hstate, hinterval⟩ := hfinal hk48
  have hpartial : P k ≤ Real.exp t := Real.sum_le_exp_of_nonneg ht.le (k + 1)
  have hupper := Real.exp_bound' ht.le (ht_small.trans hsmall_one).le (Nat.succ_pos k)
  let R : ℝ := t ^ (k + 1) * ((k : ℝ) + 2) /
    (((k + 1).factorial : ℝ) * ((k : ℝ) + 1))
  have hupper' : Real.exp t ≤ P k + R := by
    simpa only [P, R, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
      add_assoc, one_add_one_eq_two] using hupper
  have hk_real : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk_succ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hratio : ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hk_succ)).mpr
    nlinarith only [sq_nonneg (k : ℝ), hk_real]
  have hratio_nonneg : (0 : ℝ) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 := by
    positivity
  have hterm : (scale : ℝ) * t ^ k / (k.factorial : ℝ) ≤ 1 := by
    simpa only [hqk, Int.cast_one] using (hinv k).2.2.1
  have hR : (scale : ℝ) * R =
      ((scale : ℝ) * t ^ k / (k.factorial : ℝ)) * t *
        (((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2) := by
    dsimp only [R]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  have hR_bound : (scale : ℝ) * R ≤ 2 * t := by
    rw [hR]
    calc
      _ ≤ (1 * t) * (((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hterm ht.le) hratio_nonneg
      _ ≤ t * 2 := by simpa only [one_mul] using mul_le_mul_of_nonneg_left hratio ht.le
      _ = 2 * t := mul_comm _ _
  have ht_half : t < 1 / 2 := ht_small.trans (by norm_num)
  have htail_nonneg : 0 ≤ (scale : ℝ) * (Real.exp t - P k) :=
    mul_nonneg hscale.le (sub_nonneg.mpr hpartial)
  have htail : (scale : ℝ) * (Real.exp t - P k) < 1 := by
    have htail_le := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hupper') hscale.le
    linarith only [htail_le, hR_bound, ht_half]
  have hlower_sum : (L k : ℝ) ≤ (scale : ℝ) * P k := (hinv k).2.2.2.2.2.2.1
  have hupper_sum : (scale : ℝ) * P k ≤ (U k : ℝ) := (hinv k).2.2.2.2.2.2.2
  have hlower : (L k : ℝ) / (scale : ℝ) ≤ Real.exp t := by
    apply (div_le_iff₀ hscale).mpr
    calc
      _ ≤ (scale : ℝ) * P k := hlower_sum
      _ ≤ (scale : ℝ) * Real.exp t := mul_le_mul_of_nonneg_left hpartial hscale.le
      _ = Real.exp t * (scale : ℝ) := mul_comm _ _
  have hupper_out : Real.exp t ≤ ((U k : ℝ) + 1) / (scale : ℝ) := by
    apply (le_div_iff₀ hscale).mpr
    nlinarith only [htail, hupper_sum]
  refine ⟨hd, ht, ht_small, hdenom, hinv, hcap, ?_, ?_⟩
  · exact ⟨k, hk1, hk48, hqk, hfirst, hiter, hstate, hinterval,
      hlower, hupper_out, htail_nonneg, htail⟩
  · change scale ≤ (reducedTaylorInterval a d).1 ∧
      (reducedTaylorInterval a d).Ordered ∧
      (reducedTaylorInterval a d).Encloses (Real.exp t)
    rw [hinterval]
    refine ⟨(hinv k).2.2.2.2.1, ?_, ?_⟩
    · change L k ≤ U k + 1
      exact (hinv k).2.2.2.2.2.1 |>.trans (le_add_of_nonneg_right (by decide))
    · change (L k : ℝ) / (scale : ℝ) ≤ Real.exp t ∧
        Real.exp t ≤ ((U k + 1 : ℤ) : ℝ) / (scale : ℝ)
      simpa only [Int.cast_add, Int.cast_one] using And.intro hlower hupper_out

end Hilbert16.Certificate.IntervalProgram
