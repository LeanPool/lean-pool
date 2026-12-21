/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ExpGrid

/-! # Fraction-free executable Taylor kernel for the Gaussian cold table
An unreduced rational input A/B runs one forward pass: the coefficient numerator is
A^n, the common denominator B^n n!, and the signed sum is updated on that same denominator.
No rational addition chain, gcd oracle, or list of prior terms occurs inside the loop. -/

@[expose] public section

namespace C200.Coding.Resource
/-- The positive coefficient numerator, common denominator, signed sum numerator and
scalar integer work counter (including parity, abs, additions and multiplications). -/
structure TaylorReg where
  /-- Unsigned numerator of the current Taylor term, equal to `A ^ n` after step `n`. -/
  t : ℕ
  /-- Common denominator of the current term and partial sum, equal to `B ^ n * n!` after step
  `n`. -/
  d : ℕ
  /-- Signed numerator of the alternating Taylor partial sum on the current common denominator. -/
  s : ℤ
  /-- Cumulative scalar integer operation count of the Taylor pass. -/
  ops : ℕ
/-- One exact denominator lift plus a constant number of integer operations. -/
def TaylorReg.next (A B n : ℕ) (x : TaylorReg) : TaylorReg :=
  let lift := B * (n + 1)
  let t := x.t * A
  let s := x.s * (lift : ℤ)
  ⟨t, x.d * lift, if n % 2 = 0 then s - (t : ℤ) else s + (t : ℤ), x.ops + 8⟩
/-- Metered cumulative integer realization of the rational coefficient/partial pair. -/
def taylorRegs (A B : ℕ) : ℕ → TaylorReg
  | 0 => ⟨1, 1, 1, 0⟩
  | n + 1 => (taylorRegs A B n).next A B n
/-- Register interpretation compares unreduced integers to the original exact rationals. -/
theorem taylorRegs_eq (A B n : ℕ) (hp : 0 < B) :
    let r := taylorRegs A B n
    0 < r.d ∧ r.ops = 8 * n ∧
    (r.t : ℚ) / r.d = expTerm ((A : ℚ) / B) n ∧
    (r.s : ℚ) / r.d = expPartial ((A : ℚ) / B) n := by
  induction n with
  | zero => norm_num [taylorRegs, expTerm, expPartial]
  | succ n ih =>
    obtain ⟨dp, ops, term, total⟩ := ih
    let q := taylorRegs A B n
    have hD : (q.d : ℚ) ≠ 0 := by exact_mod_cast dp.ne'
    have hB : (B : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hN : ((n + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    change 0 < q.d * (B * (n + 1)) ∧ q.ops + 8 = 8 * (n + 1) ∧ _ ∧ _
    refine ⟨Nat.mul_pos dp (Nat.mul_pos hp (Nat.succ_pos _)), by simp [q, ops, Nat.mul_add], ?_, ?_⟩
    · change ((q.t * A : ℕ) : ℚ) / (q.d * (B * (n + 1)) : ℕ) = expTerm _ n * (_ / _)
      rw [←term]; push_cast; field_simp; ring
    · unfold expPartial
      rw [expTerm, ←total, ←term]
      change ((if n % 2 = 0 then q.s * (B * (n + 1) : ℕ) - (q.t * A : ℕ) else q.s * (B * (n + 1) :
        ℕ) + (q.t * A : ℕ) : ℤ) : ℚ) / (q.d * (B * (n + 1)) : ℕ) = _
      split <;> push_cast <;> field_simp <;> ring
/-- Exact binary-register coefficient and denominator before canonical reduction.
Useful for showing polynomial bit length without ever normalizing fractions. -/
theorem taylorRegs_magnitudes (A B n : ℕ) :
    (taylorRegs A B n).t = A ^ n ∧ (taylorRegs A B n).d = B ^ n * n.factorial := by
  induction n with
  | zero => simp [taylorRegs]
  | succ n ih =>
    obtain ⟨t, d⟩ := ih
    dsimp [taylorRegs, TaylorReg.next]
    rw [t, d, pow_succ, pow_succ, Nat.factorial_succ]; exact ⟨rfl, by ring⟩
/-- An integer-backed pair of partials feeds the identical directed-squaring routine. -/
def rawReduced (A B p r : ℕ) : ℚ×ℚ :=
  let b := p + r + 4
  let s := 2 ^ b
  let i := 2 * b + 1
  let lo := taylorRegs A B i
  let hi := lo.next A B i
  let a := gridLo s ((lo.s : ℚ) / lo.d)
  let c := gridHi s ((hi.s : ℚ) / hi.d)
  ((((squareLow s)^[r] a : ℕ) : ℚ) / s, (((squareUp s)^[r] c : ℕ) : ℚ) / s)
/-- Both outward integer endpoints are exactly those of the independently checked
rational evaluator, not merely another pair of approximately comparable endpoints. -/
theorem rawReduced_eq (A B p r : ℕ) (hp : 0 < B) :
    rawReduced A B p r = reducedExp ((A : ℚ) / B) p r := by
  let i := 2 * (p + r + 4) + 1
  have lo := (taylorRegs_eq A B i hp).2.2.2
  have hi := (taylorRegs_eq A B (i + 1) hp).2.2.2
  unfold rawReduced reducedExp
  change (_, _) = (_, _)
  rw [←lo, ←hi]
  rfl
end C200.Coding.Resource
