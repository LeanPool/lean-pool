/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdExpCircuit

/-! # Actual cold Gaussian dyadic numerator from a bounded rational exponent's input bits
A Boolean cutoff comparison selects the fast negligible-tail branch. Otherwise the entire
outward Taylor/tape circuit is executed. Scope is a fixed-parameter bit model, not a claim
about compilation, a particular processor, or arbitrary real-number names. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource
/-- Determine x≥p by a paid word product and comparison of the original numerator and
denominator. The value x is not decoded or tested as a real by the cutoff circuit. -/
def cutoff (H p : ℕ) (x : ℚ) : Bool × ℕ :=
  let w := H + p + 2;
  let m := times (word w p) (word w x.den)
  let c := compareWords m.1 (word w x.num.natAbs) true
  (c.1, m.2 + c.2 + 3 * w)
private theorem cutoff_ok {x : ℚ} (pos : 0 ≤ x) {H : ℕ} (fit : RFit x H) (p : ℕ) :
    ((cutoff H p x).1 = true ↔ (p : ℚ) ≤ x) ∧
      (cutoff H p x).2 ≤ (H + p + 2) * (18 * (H + p + 2) + 1) + 21 * (H + p + 2) :=
  by
  let w := H + p + 2
  have inc : 2 ^ H < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by dsimp [w]; omega)
  have pw : p < 2 ^ w :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  obtain ⟨pv, pl⟩ := word_spec w p pw
  obtain ⟨dv, dl⟩ := word_spec w x.den (fit.2.trans_lt inc)
  obtain ⟨nv, nl⟩ := word_spec w x.num.natAbs (fit.1.trans_lt inc)
  let m := times (word w p) (word w x.den)
  have mv := times_value_width (word w p) (word w x.den); rw [pv, dv, pl, dl] at mv
  have cmp := compareWords_spec m.1 (word w x.num.natAbs) true
  have pay := times_gates (word w p) (word w x.den); rw [pl, dl] at pay
  have same : ((x.num.natAbs : ℕ) : ℚ) = x.num :=
    by
    have h : ((x.num.natAbs : ℕ) : ℤ) = x.num :=
      (Int.natCast_natAbs _).trans (abs_of_nonneg (Rat.num_nonneg.mpr pos))
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℚ)) h
  constructor
  · change (compareWords m.1 (word w x.num.natAbs) true).1 = true ↔ _
    rw [cmp.1, nv, show value m.1 = _ from mv.1]
    have rp : (p : ℚ) ≤ x ↔ p * x.den ≤ x.num.natAbs := by
      calc
        _ ↔ (p : ℚ) * x.den ≤ x.num :=
          by
          conv_lhs => rhs; rw [← x.num_div_den]
          rw [le_div_iff₀ (by exact_mod_cast x.den_pos)]
        _ ↔ _ := by rw [← same]; norm_cast
    rw [rp];
    exact
      ⟨fun a => a.elim Nat.le_of_lt (fun a => a.1.le), fun a =>
        (lt_or_eq_of_le a).elim Or.inl (fun e => Or.inr ⟨e, rfl⟩)⟩
  · have mg : m.2 ≤ w * (18 * w + 1) := pay.trans (Nat.mul_le_mul_left _ (by omega))
    have cg : (compareWords m.1 (word w x.num.natAbs) true).2 ≤ 18 * w := by
      rw [cmp.2, nl]
      have b : m.1.length ≤ w + 2 * w := mv.2; omega
    change
      m.2 + (compareWords m.1 (word w x.num.natAbs) true).2 + 3 * w ≤
        w * (18 * w + 1) + 21 * w;
    omega
/-- Full scalar evaluator, returning actual fixed-grid output bits in both branches. -/
def nativeExpTape (H p : ℕ) (x : ℚ) (up : Bool) : EndpointWord :=
  let g := p + (p + 1) + 4;
  let r := p + 1
  let isTail := cutoff H p x
  if isTail.1 then
    let n := if up then shortTicks p else 0
    ⟨word (g + 1) n, isTail.2 + 2 * (g + 1)⟩
  else
    let c := kernelTape x.num.natAbs (x.den * 2 ^ r) (H + r) g r up
    ⟨c.bits, isTail.2 + 2 * (g + 1) + c.pay⟩
/-- Explicit polynomial in requested precision p and rational input height H for either
of the two literal endpoint calls making a physical Gaussian weight. -/
def nativeExpFee (H p : ℕ) : ℕ :=
  let w := H + p + 2;
  let g := p + (p + 1) + 4;
  let r := p + 1
  w * (18 * w + 1) + 21 * w + 2 * (g + 1) + kernelFee (H + r) g r
private theorem activeTick {x : ℚ} {p : ℕ} (active : x < (p : ℚ)) (up : Bool) :
    let A := x.num.natAbs;
    let B := x.den * 2 ^ (p + 1);
    let g := p + (p + 1) + 4
    (if up then (rawFixed x p).2 else (rawFixed x p).1) =
      (if up then squareUp (2 ^ g) else squareLow (2 ^ g))^[p + 1] (initialTick A B g up) :=
  by
  let A := x.num.natAbs; let B := x.den * 2 ^ (p + 1); let g := p + (p + 1) + 4
  have dp : 0 < B := Nat.mul_pos x.den_pos (by positivity)
  let j := 2 * g + 1
  have l := (taylorRegs_eq A B j dp).2.2.2
  have h := (taylorRegs_eq A B (j + 1) dp).2.2.2
  unfold rawFixed; rw [ite_eq_right (not_le.mpr active)]
  cases up
  · change _^[p + 1] (gridLo (2 ^ g) _) = _^[p + 1] (gridLo (2 ^ g) _)
    rw [l]; rfl
  · change
      _^[p + 1]
          (gridHi (2 ^ g) (((taylorRegs A B (j + 1)).s : ℚ) / (taylorRegs A B (j + 1)).d)) =
        _^[p + 1] (gridHi (2 ^ g) _)
    rw [h]; rfl
/-- The returned bit word is the *same* dyadic numerator as fixedCell uses. Its end-to-end
gate charge is bounded by nativeExpFee; no exp, table or unit-cost arithmetic oracle. -/
theorem nativeExpTape_ok {x : ℚ} (pos : 0 ≤ x) {H : ℕ} (fit : RFit x H) (p : ℕ) (up : Bool) :
    let t := nativeExpTape H p x up
    value t.bits = (if up then (rawFixed x p).2 else (rawFixed x p).1) ∧
      t.pay ≤ nativeExpFee H p :=
  by
  let c := cutoff H p x; let r := p + 1; let g := p + r + 4; let A := x.num.natAbs;
  let B := x.den * 2 ^ r
  obtain ⟨ch, cg⟩ := cutoff_ok pos fit p
  by_cases test : c.1 = true
  · have large := ch.mp test
    have qfit : shortTicks p < 2 ^ (g + 1) :=
      by
      dsimp [shortTicks, g, r]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    unfold nativeExpTape; change c.1 = true at test
    simp only [show (cutoff H p x).1 = true from test, ite_true, rawFixed, ite_eq_left large]
    constructor
    · cases up
      · exact (word_spec _ _ (by positivity)).1
      · exact (word_spec _ _ qfit).1
    · dsimp only [nativeExpFee]; omega
  · have ac : x < (p : ℚ) := lt_of_not_ge (fun h => test (ch.mpr h))
    have dp : 0 < B := Nat.mul_pos x.den_pos (by positivity)
    have range : 2 * A ≤ B :=
      by
      have v := rat_num_bound (by rw [abs_of_nonneg pos]; exact ac.le)
      have v' := Nat.mul_le_mul_left 2 v
      have u := Nat.mul_le_mul_right x.den (Nat.lt_two_pow_self (n := p)).le
      dsimp [A, B, r]; rw [pow_succ]; nlinarith only [v', u]
    have ib : B ≤ 2 ^ (H + r) := by rw [pow_add]; exact Nat.mul_le_mul_right _ fit.2
    obtain ⟨ans, _, cost⟩ := kernelTape_ok dp range ib g r up
    unfold nativeExpTape
    simp only [show ¬(cutoff H p x).1 = true from test]
    exact ⟨ans.trans (activeTick ac up).symm, Nat.add_le_add (Nat.add_le_add_right cg _) cost⟩
end C200.Coding.InnerBits
