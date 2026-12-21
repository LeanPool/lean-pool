/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdTaylorWires

/-! # Complete forward Taylor tape and polynomial gate bound
The sequence of branch parities and increment words is determined in advance by the
precision request, not by a real parameter or a lookup oracle. Both signed accumulators
and all intermediate quantities stay in polynomially many cells. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource
/-- A word width covering all input constants and each of the four unsigned registers. -/
def taylorWidth (H S : ℕ) : ℕ := H + S * (H + S) + (S + 2)
/-- Start the tape at (1,1,1,0), then execute each bounded padded update. -/
def wireRun (w : ℕ) (A B : List Bool) : ℕ → TaylorWires
  | 0 => ⟨[true], [true], [true], [], 0⟩
  | n + 1 => wireStep w A B (word w (n + 1)) (decide (n % 2 = 0)) (wireRun w A B n)
/-- Uniform *actual* Boolean work, including multiplications and additions, through every
prefix of the numerical Taylor loop. There are no unit-cost rational arithmetic steps. -/
theorem wireRun_ok {A B H S : ℕ} (ab : A ≤ B) (bp : 0 < B) (input : B ≤ 2 ^ H) {j : ℕ} (upto : j ≤
  S) :
    let w := taylorWidth H S; let v := wireRun w (word w A) (word w B) j
    v.Match (fourStream A B j) w ∧ v.pay ≤ j * stepFee w := by
  let w := taylorWidth H S
  have wp : 0 < w := by dsimp [w, taylorWidth]; omega
  have over : S * (H + S) + (S + 2) ≤ w := by dsimp [w, taylorWidth]; omega
  have cap : 2 ^ (S * (H + S) + (S + 2)) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) over
  have inp : B < 2 ^ w := input.trans_lt (Nat.pow_lt_pow_right (by decide) (by
    dsimp [w, taylorWidth]; omega))
  have fa : FitsWire (word w A) A w := ⟨(word_spec _ _ (ab.trans_lt inp)).1,
    (word_spec _ _ (ab.trans_lt inp)).2.le⟩
  have fb : FitsWire (word w B) B w := ⟨(word_spec _ _ inp).1, (word_spec _ _ inp).2.le⟩
  induction j with
  | zero =>
    constructor
    · have f : FitsWire [true] 1 w := ⟨rfl, wp⟩; have zero : FitsWire [] 0 w := ⟨rfl, Nat.zero_le _⟩
      exact ⟨f, f, f, zero⟩
    · simp [wireRun]
  | succ j ih =>
    obtain ⟨m, c⟩ := ih (Nat.le_of_succ_le upto)
    obtain ⟨f1, f2, f3, f4⟩ := four_width ab bp input upto
    have lim : j + 1 < 2 ^ w := upto.trans_lt ((Nat.lt_two_pow_self (n := S)).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp [w, taylorWidth]; omega)))
    have idx : FitsWire (word w (j + 1)) (j + 1) w := ⟨(word_spec _ _ lim).1,
      (word_spec _ _ lim).2.le⟩
    have dp : 0 < (fourStream A B j).d := by rw [(four_eq ..).2.1]; exact (taylorRegs_eq A B j bp).1
    obtain ⟨fit, pay⟩ := wireStep_ok m fa fb idx dp ⟨f1.trans_le cap, f2.trans_le cap,
      f3.trans_le cap, f4.trans_le cap⟩
    refine ⟨fit, pay.trans ?_⟩
    rw [Nat.succ_mul]; exact Nat.add_le_add_right c _
/-- Exact original fraction-free coefficients and signed sum *as words*. The processor
can keep the positive/negative numerators separate until projection. -/
theorem wireRun_exact {A B H S j : ℕ} (ab : A ≤ B) (bp : 0 < B) (input : B ≤ 2 ^ H) (upto : j ≤ S) :
    let w := taylorWidth H S
    let v := wireRun w (word w A) (word w B) j
    let raw := taylorRegs A B j
    value v.t = raw.t ∧ value v.d = raw.d ∧ (value v.p : ℤ) - value v.m = raw.s ∧
      v.pay ≤ j * stepFee w := by
  obtain ⟨m, c⟩ := wireRun_ok ab bp input upto; obtain ⟨a, b, s⟩ := four_eq A B j
  exact ⟨m.t.v.trans a, m.d.v.trans b, by rw [m.p.v, m.m.v]; exact s, c⟩
end C200.Coding.InnerBits
