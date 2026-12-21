/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6CompactPostRank

/-! # storage and readout Compact Post Threshold -/

@[expose] public section

namespace C200.P6.Public.Post
open C200.Coding.InnerBits hiding value
open C200.P6.Denotation

private theorem expW_exact (H : ℕ) (xs : List Bool) (n : ℕ) :
    let base := C200.Coding.InnerBits.value xs
    C200.Coding.InnerBits.value (expW H xs n).1 = base ^ n % 2 ^ H ∧
      (expW H xs n).1.length = H ∧
        (expW H xs n).2 = 2 * H + 1 + n * ((mulProfile (bits H base) H).2 + 4 * H + 2) :=
  by
  intro base
  induction n with
  | zero => simp [expW, pad_spec, C200.Coding.InnerBits.value]
  | succ n ih =>
    obtain ⟨v, w, c⟩ := ih
    let mul := timesMod H (pad H xs) (expW H xs n).1
    have fee : mul.2 = (mulProfile (bits H base) H).2 + 2 * H + 1 :=
      by
      have p := congrArg Prod.snd (mulProfile_exact (pad H xs) (expW H xs n).1)
      rw [pad_eq_bits, w] at p
      change _ = (times (bits H base) (expW H xs n).1).2 at p
      simp only [mul, timesMod, pad_eq_bits]
      rw [← p]
    simp only [expW]
    refine ⟨?_, (pad_spec ..).1, ?_⟩
    · simp only [timesMod, (pad_spec ..).2, (times_value_width ..).1, v]
      change (base % 2 ^ H * (base ^ n % 2 ^ H)) % 2 ^ H = _
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, pow_succ']
    · change (expW H xs n).2 + mul.2 + 2 * H + 1 = _
      rw [c, fee, Nat.add_mul, one_mul]
      omega

private theorem thresholdSearch_exact (H den : ℕ) (target : List Bool)
    (ht : target.length ≤ H) (n low high : ℕ) (hl : low < 2 ^ H) (hh : high < 2 ^ H) :
    thresholdSearch H den (C200.Coding.InnerBits.value target) n low high =
      let q := capSearch H den target n (bits H low) (bits H high)
      (C200.Coding.InnerBits.value q.1, q.2) :=
  by
  induction n generalizing low high with
  | zero =>
    simp only [thresholdSearch, capSearch, ← value_eq, value_bits, Nat.mod_eq_of_lt hh]
  | succ n ih =>
    let lo := bits H low
    let hi := bits H high
    let test := C200.Coding.InnerBits.plus lo [] true
    let done := leWire hi test.1
    have lv : C200.Coding.InnerBits.value lo = low := by
      rw [← value_eq, value_bits, Nat.mod_eq_of_lt hl]
    have hv : C200.Coding.InnerBits.value hi = high := by
      rw [← value_eq, value_bits, Nat.mod_eq_of_lt hh]
    have lw : lo.length = H := length_bits _ _
    have hw : hi.length = H := length_bits _ _
    have tl : test.1.length = H + 1 := by simp [test, (plus_spec ..).2.1, lw]
    have tc : test.2 = 6 * H := by simp [test, (plus_spec ..).2.2, lw]
    have dv : done.1 = decide (high ≤ low + 1) := by
      simp [done, test, (leWire_spec ..).1, (plus_spec ..).1, lv, hv,
        C200.Coding.InnerBits.value]
    have dc : done.2 = 6 * (H + 1) := by simp [done, (leWire_spec ..).2, tl, hw]
    by_cases stop : high ≤ low + 1
    · have eq : done.1 = true := by simp [dv, stop]
      simp only [thresholdSearch, capSearch, stop, ite_true]
      change
        (high, _) =
          let q := if done.1 then (hi, test.2 + done.2 + 1) else _
          (C200.Coding.InnerBits.value q.1, q.2)
      simp [eq, hv, tc, dc]
    · have eq : done.1 = false := by simp [dv, stop]
      let both := C200.Coding.InnerBits.plus lo hi false
      let mid := (low + high) / 2
      let midBits := pad H both.1.tail
      have ml : mid < 2 ^ H := by dsimp [mid]; omega
      have bv : C200.Coding.InnerBits.value both.1 = low + high := by
        simp [both, (plus_spec ..).1, lv, hv]
      have bw : both.2 = 6 * H := by simp [both, (plus_spec ..).2.2, lw, hw]
      have bh : both.1.drop 1 = both.1.tail := by cases both.1 <;> rfl
      have mb : midBits = bits H mid :=
        by
        rw [show midBits = pad H both.1.tail by rfl, pad_eq_bits, ← bh, drop_value, bv]
        rfl
      let pw := expW H midBits den
      let pred := leWire target pw.1
      have mv : C200.Coding.InnerBits.value midBits = mid := by
        rw [mb, ← value_eq, value_bits, Nat.mod_eq_of_lt ml]
      have power := expW_exact H midBits den
      have pv : C200.Coding.InnerBits.value pw.1 = mid ^ den % 2 ^ H := by
        simpa only [mv] using power.1
      have pc : pw.2 = 2 * H + 1 + den * ((mulProfile (bits H mid) H).2 + 4 * H + 2) := by
        simpa only [mv] using power.2.2
      have pr : pred.1 = decide (C200.Coding.InnerBits.value target ≤ mid ^ den % 2 ^ H) := by
        rw [show pred = leWire target pw.1 by rfl, (leWire_spec ..).1, pv]
      have pf : pred.2 = 6 * H := by
        rw [show pred = leWire target pw.1 by rfl, (leWire_spec ..).2, power.2.1,
          max_eq_right ht]
      have l := ih low mid hl ml
      have r := ih mid high ml hh
      let cutoff := C200.Coding.InnerBits.value target
      by_cases go : cutoff ≤ mid ^ den % 2 ^ H
      · have pe : pred.1 = true := by simp [pr, go, cutoff] at *
        simp only [thresholdSearch, capSearch, stop, ite_false]
        change
          _ =
            let q :=
              if done.1 then _
              else
                let out :=
                  if pred.1 then capSearch H den target n lo midBits
                  else capSearch H den target n midBits hi
                (out.1, out.2 + test.2 + done.2 + both.2 + 2 * H + 1 + pw.2 + pred.2 + 2)
            (C200.Coding.InnerBits.value q.1, q.2)
        simp only [eq, pe, Bool.false_eq_true, ite_false, ite_true, mb, tc, dc, bw, pc, pf]
        have go' : C200.Coding.InnerBits.value target ≤ ((low + high) / 2) ^ den % 2 ^ H := go
        rw [ite_eq_left go', l]
        dsimp [mid, lo, hi]
        congr 1
        omega
      · have pe : pred.1 = false := by
          simp [pr, show ¬C200.Coding.InnerBits.value target ≤ mid ^ den % 2 ^ H by exact go]
        simp only [thresholdSearch, capSearch, stop, ite_false]
        change
          _ =
            let q :=
              if done.1 then _
              else
                let out :=
                  if pred.1 then capSearch H den target n lo midBits
                  else capSearch H den target n midBits hi
                (out.1, out.2 + test.2 + done.2 + both.2 + 2 * H + 1 + pw.2 + pred.2 + 2)
            (C200.Coding.InnerBits.value q.1, q.2)
        simp only [eq, pe, Bool.false_eq_true, ite_false, mb, tc, dc, bw, pc, pf]
        have go' : ¬C200.Coding.InnerBits.value target ≤ ((low + high) / 2) ^ den % 2 ^ H :=
          go
        rw [ite_eq_right go', r]
        dsimp [mid, lo, hi]
        congr 1
        omega

theorem threshold_exact (num den L : ℕ) :
    threshold num den L =
      (C200.Coding.InnerBits.value (thresholdW num den L).1, (thresholdW num den L).2) :=
  by
  let a := num * L
  let H := a * (den + 1) + 1
  have hw : a < H := by dsimp [H]; rw [Nat.mul_add, Nat.mul_one]; omega
  have one := powerWire_spec a
  have fit : 2 ^ a < 2 ^ H := Nat.pow_lt_pow_right (by decide) hw
  have search :=
    thresholdSearch_exact H den (powerWire a) (by rw [one.1]; omega) a 0 (2 ^ a)
      (Nat.two_pow_pos _) fit
  rw [one.2] at search
  simp [threshold, thresholdW, ← show a = num * L by rfl, ← show H = a * (den + 1) + 1 by rfl,
    pad_eq_bits, one.2, C200.Coding.InnerBits.value, search]

end C200.P6.Public.Post
