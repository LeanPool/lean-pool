/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WirePhysicalRate

/-! # Threshold preprocessor: exact integer bisection executed by Boolean wires -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding.Resource

/-- Unsigned inclusive test on actual variable-length words. -/
def leWire (a b : List Bool) :=
  compareWords a b true
theorem leWire_spec (a b : List Bool) :
    (leWire a b).1 = decide (value a ≤ value b) ∧
      (leWire a b).2 = 6 * max a.length b.length :=
  by
  have h := compareWords_spec a b true
  refine ⟨Bool.eq_iff_iff.mpr ?_, h.2⟩
  simp [leWire, h.1, le_iff_lt_or_eq]

/-- Signed/two's-complement width-H multiplication repeatedly produces the
ordinary unsigned power modulo 2^H. The exponent is a fixed design constant. -/
def expW (H : ℕ) (xs : List Bool) : ℕ → List Bool × ℕ
  | 0 => (pad H [true], 2 * H + 1)
  | j + 1 =>
    let p := expW H xs j;
    let v := timesMod H (pad H xs) p.1;
    (v.1, p.2 + v.2 + 2 * H + 1)

/-- The gate budget of one multiplication at width `H`. -/
def mulPrice (H : ℕ) :=
  H * (6 * (3 * H) + 1) + 4 * H + 2

/-- Fixed-width power uses only bounded bit multiplications (not a unit-time
integer exponentiation), including initialization. -/
theorem expW_spec (H : ℕ) (xs : List Bool) (j : ℕ) :
    (expW H xs j).1.length = H ∧
      residue H (expW H xs j).1 = (residue H xs) ^ j ∧
        (expW H xs j).2 ≤ 2 * H + 1 + j * mulPrice H :=
  by
  induction j with
  | zero => simp only [expW, (pad_spec ..).1, residue_pad]; simp [residue, value]
  | succ j
    ih =>
    have mt := timesMod_spec H (pad H xs) (expW H xs j).1 (pad_spec ..).1 ih.1
    refine ⟨mt.2.1, ?_, ?_⟩
    · rw [expW, mt.1, residue_pad, ih.2.1, pow_succ']
    · have c := mt.2.2; have pred := ih.2.2
      simp only [expW]; unfold mulPrice at *; rw [Nat.add_mul, one_mul]; omega

/-- One bisection step: even when lo+hi requires one extra bit, shift
before trimming; preserve the comparison's equality branch exactly. -/
def capSearch (H den : ℕ) (target : List Bool) : ℕ → List Bool → List Bool → List Bool × ℕ
  | 0, _, hi => (hi, 0)
  | fuel + 1, lo, hi =>
    let l1 := plus lo [] true
    let done := leWire hi l1.1
    if done.1 then (hi, l1.2 + done.2 + 1)
    else
      let ph := plus lo hi false
      let mid := pad H ph.1.tail
      let power := expW H mid den
      let pred := leWire target power.1
      let r :=
        if pred.1 then capSearch H den target fuel lo mid
        else capSearch H den target fuel mid hi
      (r.1, r.2 + l1.2 + done.2 + ph.2 + 2 * H + 1 + power.2 + pred.2 + 2)

/-- The gate budget of one threshold iteration at width `H` and exponent `den`. -/
def capPrice (H den : ℕ) :=
  30 * (H + 1) + den * mulPrice H + 6 * (H + 1) + 10

/-- Exact bisection relative to its original integer program and polynomial
Boolean gate count per iteration. Explicit bracket/power width prevents masked
midpoints from changing the sign of any comparison. -/
theorem capSearch_spec (H den : ℕ) (target : List Bool) (ht : target.length ≤ H) (fuel : ℕ)
    (lo hi : List Bool) (hl : lo.length = H) (hh : hi.length = H)
    (order : value lo ≤ value hi) (bound : (value hi) ^ den < 2 ^ H) :
    value (capSearch H den target fuel lo hi).1 =
        (firstPower den (value target) fuel (value lo) (value hi)).1 ∧
      (capSearch H den target fuel lo hi).2 ≤ fuel * capPrice H den :=
  by
  induction fuel generalizing lo hi with
  | zero => simp [capSearch, firstPower]
  | succ t ih =>
    let low := value lo; let high := value hi
    let done := leWire hi (plus lo [] true).1
    have l1 := plus_spec lo [] true
    have de : done.1 = decide (high ≤ low + 1) := by
      simp [done, leWire_spec, high, low, l1.1, value]
    have dcost : done.2 ≤ 6 * (H + 1) := by simp [done, (leWire_spec ..).2, l1.2.1, hl, hh]
    have lcost : (plus lo [] true).2 = 6 * H := by simp [l1.2.2, hl]
    by_cases terminal : high ≤ low + 1
    · have z : done.1 = true := by simp [de, terminal]
      simp only [capSearch, firstPower, show (leWire hi (plus lo [] true).1).1 = true from z,
        ite_true, show value hi ≤ value lo + 1 from terminal]
      refine ⟨trivial, ?_⟩
      change (plus lo [] true).2 + done.2 + 1 ≤ _
      unfold capPrice; rw [Nat.add_mul, one_mul]; omega
    · let both := plus lo hi false
      let mid := pad H both.1.tail
      let av := (low + high) / 2
      have pre := plus_spec lo hi false
      have sum : value both.1 = low + high := by simp [both, pre.1, low, high]
      have tl : value both.1.tail = av := by
        have e := tail_id both.1
        cases b : lowBit both.1 <;> simp [b] at e <;> dsimp [av] <;> omega
      have me : value mid = av :=
        by
        rw [show value mid = value both.1.tail % 2 ^ H from (pad_spec ..).2, tl,
          Nat.mod_eq_of_lt]
        exact
          lt_of_le_of_lt (by dsimp [av]; omega : av ≤ high)
            (by simpa [hh, high] using value_fits hi)
      have mlen : mid.length = H := (pad_spec ..).1
      have less : av ≤ high := by dsimp [av]; omega
      have more : low ≤ av := by dsimp [av, low, high] at *; omega
      have mfit : av ^ den < 2 ^ H := (Nat.pow_le_pow_left less den).trans_lt bound
      let e := expW H mid den
      have ps := expW_spec H mid den
      have ex : value e.1 = av ^ den :=
        by
        apply
          Nat.ModEq.eq_of_lt_of_lt _
            ((value_fits _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ps.1.le)) mfit
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        change residue H e.1 = _
        rw [ps.2.1]; simp [residue, me]
      have pe : (leWire target e.1).1 = decide (value target ≤ av ^ den) := by
        rw [(leWire_spec ..).1, ex]
      have pc : (leWire target e.1).2 ≤ 6 * H := by
        rw [(leWire_spec ..).2, ps.1, max_eq_right ht]
      have c1 : e.2 ≤ 2 * H + 1 + den * mulPrice H := ps.2.2
      have sc : both.2 ≤ 6 * H := by simp [both, pre.2.2, hl, hh]
      have no : done.1 = false := by simp [de, terminal]
      have left := ih lo mid hl mlen (by simpa [me] using more) (by simpa [me] using mfit)
      have right := ih mid hi mlen hh (by simpa [me] using less) bound
      simp only [capSearch, firstPower,
        show (leWire hi (plus lo [] true).1).1 = false from no, Bool.false_eq_true, ite_false,
        show ¬value hi ≤ value lo + 1 from terminal]
      change
        value
              (if (leWire target e.1).1 then capSearch H den target t lo mid
                else capSearch H den target t mid hi).1 =
            (if value target ≤ av ^ den then firstPower den (value target) t low av
              else firstPower den (value target) t av high).1 ∧
          (if (leWire target e.1).1 then capSearch H den target t lo mid
                              else capSearch H den target t mid hi).2 +
                            (plus lo [] true).2 +
                          done.2 +
                        both.2 +
                      2 * H +
                    1 +
                  e.2 +
                (leWire target e.1).2 +
              2 ≤
            _
      by_cases tested : value target ≤ av ^ den
      · simp only [pe, tested, decide_true, ite_true]
        refine ⟨by simpa [me, low] using left.1, ?_⟩
        have limit := left.2
        rw [Nat.add_mul, one_mul]; unfold capPrice at *; omega
      · simp only [pe, tested, decide_false, Bool.false_eq_true, ite_false]
        refine ⟨by simpa [me, high] using right.1, ?_⟩
        have limit := right.2
        rw [Nat.add_mul, one_mul]; unfold capPrice at *; omega

end C200.Coding.InnerBits
