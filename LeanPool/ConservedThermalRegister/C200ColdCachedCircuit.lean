/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdNormalization

/-! # Complete Gaussian row cache circuit on the original signed lattice model
The scan includes both exponential endpoints, the true partition with both tail
corrections, all binary divisions, positive residual subtraction, and its one insertion. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource Finset
/-- A full, addressable word array and the sum of gate/structural charges actually emitted.
The integer charge accumulators themselves only describe cost; they do not choose data. -/
structure WireRow (b : ℕ) where
  /-- The cached bit word at each site, indexed around the origin. -/
  rows : SiteArray (List Bool) b
  /-- The work charged to produce the cached row. -/
  pay : ℕ
/-- Once-only array traversal and scanner overhead on a conventional sequential bounded tape:
use a deliberately loose quadratic scan allowance for zero-origin selection and word fetches.
The primitive gates themselves are included separately. -/
def scanFee (b : ℕ) : ℕ :=
  40 * (2 * b + 2) ^ 2 * (cacheWidth b + 1)
/-- Normalize an already-populated array of paid low/high endpoint tapes. -/
def rowCircuit {b : ℕ} (c : Cells b) : WireRow b :=
  let w := cacheWidth b;
  let u := partitionTape c
  let qs := SiteArray.build (preCell c u.bits)
  let z := numeralSum qs
  let res := clampTape w (word w (2 ^ b)) z.bits
  let a := plus (qs.get none).q res.1 false
  let out := SiteArray.build (fun i => if i = none then a.1 else (qs.get i).q)
  let charges := ∑ i, ((c.get i).1.pay + (c.get i).2.pay + (qs.get i).pay)
  ⟨out, charges + u.pay + z.pay + res.2 + a.2 + scanFee b⟩
/-- Elementary upper bound for all non-Gaussian gates and charged traversal work in the
normalization of a row of length 2b+1 at width O(b). -/
def coldPostFee (b : ℕ) : ℕ :=
  let w := cacheWidth b
  (2 * b + 1) * divFee w + (2 * b + 2) * (8 * (w + 1)) + (2 * b + 1) * (8 * (w + 1)) +
        16 * (w + 1) +
      6 * w +
    scanFee b
/--
Native output and actual-gate aggregate for a row from an *arbitrary* valid endpoint cache.
This theorem isolates table normalization from the construction of the endpoint values. -/
theorem rowCircuit_ok {b : ℕ} {v : Sites b → ℕ × ℕ} {c : Cells b} (cv : c.Valid v) :
    let z := rowCircuit c;
    let a := remTicks (2 ^ b) (denTicks v) v
    (∀ i, value (z.rows.get i) = a i + (if i = none then 2 ^ b - ∑ j, a j else 0)) ∧
      z.pay ≤ (∑ i, ((c.get i).1.pay + (c.get i).2.pay)) + coldPostFee b :=
  by
  let w := cacheWidth b; let u := partitionTape c;
  let qs := SiteArray.build (preCell c u.bits)
  let z := numeralSum qs; let res := clampTape w (word w (2 ^ b)) z.bits
  let a := plus (qs.get none).q res.1 false; let n := remTicks (2 ^ b) (denTicks v) v
  have ⟨uv, uw, uc⟩ := partitionTape_ok cv
  have qq (i) :
    value (qs.get i).q = n i ∧ (qs.get i).q.length ≤ w ∧ (qs.get i).pay ≤ divFee w := by
    dsimp only [qs]; rw [SiteArray.get_build]; exact preCell_ok cv uv uw i
  have ⟨zv, zw, zc⟩ := numeralSum_ok cv uv uw
  have wn :=
    word_spec w (2 ^ b) (Nat.pow_lt_pow_right (by decide) (by dsimp [w, cacheWidth]; omega))
  have ⟨rv, rw', rc⟩ := clampTape_ok wn.2.le zw
  have resVal : value res.1 = 2 ^ b - ∑ i, n i := by
    rw [show value res.1 = _ from rv, wn.1, zv]
  have ⟨av, _, ac⟩ := plus_spec (qs.get none).q res.1 false
  have aVal : value a.1 = n none + (2 ^ b - ∑ i, n i) := by
    rw [show value a.1 = _ from av, (qq none).1, resVal]; rfl
  have ag : a.2 ≤ 6 * w := by
    rw [show a.2 = _ from ac]
    exact Nat.mul_le_mul_left _ (max_le (qq none).2.1 rw')
  constructor
  · intro i
    change
      value ((SiteArray.build (fun k => if k = none then a.1 else (qs.get k).q)).get i) = _
    rw [SiteArray.get_build]; by_cases e : i = none
    · subst i; simpa only [ite_true] using aVal
    · simp only [e, ite_false, add_zero]; exact (qq i).1
  · have hq := sum_le_sum (s := univ) (fun i _ => (qq i).2.2)
    have card : Fintype.card (Sites b) = 2 * b + 1 := by simp [Sites, Nat.mul_comm]
    simp only [sum_const, card_univ, card, nsmul_eq_mul, Nat.cast_id] at hq
    change
      (∑ i, ((c.get i).1.pay + (c.get i).2.pay + (qs.get i).pay)) + u.pay + z.pay + res.2 +
            a.2 +
          scanFee b ≤
        _
    rw [sum_add_distrib]; dsimp only [coldPostFee]
    change u.pay ≤ (2 * b + 2) * (8 * (w + 1)) at uc
    change z.pay ≤ (2 * b + 1) * (8 * (w + 1)) at zc
    change res.2 ≤ 16 * (w + 1) at rc
    change
      _ ≤
        _ +
          ((2 * b + 1) * divFee w + (2 * b + 2) * (8 * (w + 1)) +
                  (2 * b + 1) * (8 * (w + 1)) +
                16 * (w + 1) +
              6 * w +
            scanFee b)
    omega
/--
The full numerical/normalization array circuit, charged only once across all retained sites.
-/
def actualRowCircuit (B : Box) (b H : ℕ) : WireRow b :=
  rowCircuit (SiteArray.build (nativeCellTapes B b H))
/-- Combined bit-gate cap for computing the full native Gaussian row from addressed
endpoint rationals of the parameter box (height of all four supplied outputs ≤ H). -/
def rowCircuitFee (H b : ℕ) :=
  (2 * b + 1) * (2 * nativeExpFee (addressHeight b H) b) + coldPostFee b
/-- The full Gaussian likelihood row used by the frozen physical receiver is now gate-bounded,
including the exact, original, zero-site residual. Rational preprocessing of the *input*
parameter endpoints to form the two exponent fractions is not a transcendental call. -/
theorem actualRowCircuit_ok {B : Box} {b H : ℕ} (fit : B.Fits H) (lo : 0 < B.cold)
    (hi : 0 < B.hot) :
    (∀ i, value ((actualRowCircuit B b H).rows.get i) = filled (nativeCell B b b) (2 ^ b) i) ∧
      (actualRowCircuit B b H).pay ≤ rowCircuitFee H b :=
  by
  have cv := trueCellsValid (b := b) fit lo hi
  obtain ⟨vals, gates⟩ := rowCircuit_ok cv
  constructor
  · intro i
    rw [← bitColdRow_exact fit lo hi]
    let v := fixedCell B b
    have e :
      (SiteArray.build
            (fun j : Sites b =>
              let t := nativeCellTapes B b H j;
              (value t.1.bits, value t.2.bits))).get =
        v :=
      by funext j; rw [SiteArray.get_build]; exact (nativeCellTapes_ok fit lo hi j).1
    have digits (j : Sites b) :
      value (coldBitRound b (denTicks v) (2 ^ b * (v j).1)).q =
        remTicks (2 ^ b) (denTicks v) v j :=
      (coldBitRound_spec lo hi b j).1
    simp only [bitColdRow, e]; simp only [SiteArray.get_build, digits]; exact vals i
  · exact gates.trans (Nat.add_le_add_right (totalTapecost_le fit lo hi) _)
end C200.Coding.InnerBits
