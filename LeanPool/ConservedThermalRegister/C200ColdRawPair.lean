/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdOriginalCost

/-! # GCD-free abscissae for actual Gaussian evaluation
Cold parameters need not be normalized after every arithmetic operation. Feed the same
bounded bit evaluator any *unreduced* nonnegative numerator and positive denominator
with the correct represented value. No rational-GCD complexity premise is necessary. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource
/-- Branch on the exact comparison p*D≤A, for the non-reduced exponent A/D. -/
def rawCut (h p A D : ℕ) : Bool × ℕ :=
  let w := h + p + 2;
  let m := times (word w p) (word w D)
  let c := compareWords m.1 (word w A) true
  (c.1, m.2 + c.2 + 3 * w)
private theorem rawCut_ok {h A D : ℕ} (a : A ≤ 2 ^ h) (d : D ≤ 2 ^ h) (p : ℕ) :
    ((rawCut h p A D).1 = true ↔ p * D ≤ A) ∧
      (rawCut h p A D).2 ≤ (h + p + 2) * (18 * (h + p + 2) + 1) + 21 * (h + p + 2) :=
  by
  let w := h + p + 2
  have inc : 2 ^ h < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by dsimp [w]; omega)
  have pw : p < 2 ^ w :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  obtain ⟨pv, pl⟩ := word_spec w p pw; obtain ⟨dv, dl⟩ := word_spec w D (d.trans_lt inc);
  obtain ⟨nv, nl⟩ := word_spec w A (a.trans_lt inc)
  let m := times (word w p) (word w D)
  have mv := times_value_width (word w p) (word w D); rw [pv, dv, pl, dl] at mv
  have cmp := compareWords_spec m.1 (word w A) true
  have pay := times_gates (word w p) (word w D); rw [pl, dl] at pay
  constructor
  · change (compareWords m.1 (word w A) true).1 = true ↔ _
    rw [cmp.1, nv, show value m.1 = _ from mv.1]
    exact
      ⟨fun b => b.elim Nat.le_of_lt (fun b => b.1.le), fun z =>
        (lt_or_eq_of_le z).elim Or.inl (fun e => Or.inr ⟨e, rfl⟩)⟩
  · have mg : m.2 ≤ w * (18 * w + 1) := pay.trans (Nat.mul_le_mul_left _ (by omega))
    have cg : (compareWords m.1 (word w A) true).2 ≤ 18 * w := by
      rw [cmp.2, nl]
      have b : m.1.length ≤ w + 2 * w := mv.2; omega
    change m.2 + (compareWords m.1 (word w A) true).2 + 3 * w ≤ w * (18 * w + 1) + 21 * w;
    omega
/-- Native scalar endpoint, with no canonical rational normalization. -/
def rawPairTape (h p A D : ℕ) (up : Bool) : EndpointWord :=
  let g := p + (p + 1) + 4;
  let r := p + 1;
  let c := rawCut h p A D
  if c.1 then ⟨word (g + 1) (if up then shortTicks p else 0), c.2 + 2 * (g + 1)⟩
  else
    let res := kernelTape A (D * 2 ^ r) (h + r) g r up
    ⟨res.bits, c.2 + 2 * (g + 1) + res.pay⟩
/-- The original rational enclosure in the active branch evaluates to these same integer
ticks, independent of whether A/D is stored in lowest terms. -/
private theorem raw_active {A D p : ℕ} (dp : 0 < D) (ac : A < p * D) (up : Bool) :
    let x : ℚ := (A : ℚ) / D;
    let r := p + 1;
    let g := p + r + 4
    let z :=
      (if up then squareUp (2 ^ g) else squareLow (2 ^ g))^[r]
        (initialTick A (D * 2 ^ r) g up)
    (z : ℚ) / gridSize p = (if up then (expEnclose x p).2 else (expEnclose x p).1) :=
  by
  have dp' : 0 < (D : ℚ) := by exact_mod_cast dp
  have cmp : (A : ℚ) / D < p := (div_lt_iff₀ dp').mpr (by exact_mod_cast ac)
  have y : (A : ℚ) / (D * 2 ^ (p + 1) : ℕ) = ((A : ℚ) / D) / (2 : ℚ) ^ (p + 1) := by
    push_cast; rw [div_div]
  dsimp only
  unfold expEnclose; rw [ite_eq_right (not_le.mpr cmp)]
  cases up <;> dsimp only [initialTick, reducedExp] <;> rw [y] <;> rfl
/-- Raw integer numerator/denominator inputs give the *same* finite Gaussian grid digits,
with no penalty beyond their actual bit-height. -/
theorem rawPairTape_ok {A D h : ℕ} (dp : 0 < D) (a : A ≤ 2 ^ h) (d : D ≤ 2 ^ h) (p : ℕ)
    (up : Bool) :
    let x : ℚ := (A : ℚ) / D;
    let out := rawPairTape h p A D up
    value out.bits = (if up then (rawFixed x p).2 else (rawFixed x p).1) ∧
      out.pay ≤ nativeExpFee h p :=
  by
  let r := p + 1; let g := p + r + 4; let c := rawCut h p A D; let x : ℚ := (A : ℚ) / D
  have dp' : 0 < (D : ℚ) := by exact_mod_cast dp
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  obtain ⟨ch, co⟩ := rawCut_ok a d p
  by_cases e : c.1 = true
  · have yes : (p : ℚ) ≤ x := (le_div_iff₀ dp').mpr (by exact_mod_cast ch.mp e)
    have sf : shortTicks p < 2 ^ (g + 1) := by
      dsimp [shortTicks, g, r]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    unfold rawPairTape
    simp only [show (rawCut h p A D).1 = true from e, ite_true]
    change
      value (word (g + 1) _) = (if up then (rawFixed x p).2 else (rawFixed x p).1) ∧ _ ≤ _
    unfold rawFixed; rw [ite_eq_left yes]
    constructor
    · cases up
      · exact (word_spec _ _ (by positivity)).1
      · exact (word_spec _ _ sf).1
    · dsimp only [nativeExpFee]; omega
  · have no : A < p * D := lt_of_not_ge (fun z => e (ch.mpr z))
    have bound : 2 * A ≤ D * 2 ^ r :=
      by
      have := Nat.mul_le_mul_left 2 no.le
      have := Nat.mul_le_mul_right D (Nat.lt_two_pow_self (n := p)).le
      dsimp [r]; rw [pow_succ]; nlinarith
    have den : D * 2 ^ r ≤ 2 ^ (h + r) := by
      rw [pow_add 2 h r]
      exact Nat.mul_le_mul_right _ d
    obtain ⟨v, _, pay⟩ := kernelTape_ok (Nat.mul_pos dp (by positivity)) bound den g r up
    have old := fixed_decodes x0 p
    have z := raw_active dp no up
    have same :
      (if up then (rawFixed x p).2 else (rawFixed x p).1 : ℕ) =
        (if up then squareUp (2 ^ g) else squareLow (2 ^ g))^[r]
          (initialTick A (D * 2 ^ r) g up) :=
      by
      have gs : (gridSize p : ℚ) ≠ 0 := by unfold gridSize; positivity
      cases up
      · have both := (congrArg Prod.fst old).trans z.symm
        exact_mod_cast (div_left_inj₀ gs).mp both
      · have both := (congrArg Prod.snd old).trans z.symm
        exact_mod_cast (div_left_inj₀ gs).mp both
    unfold rawPairTape; simp only [show ¬(rawCut h p A D).1 = true from e]
    exact ⟨v.trans same.symm, Nat.add_le_add (Nat.add_le_add_right co _) pay⟩
end C200.Coding.InnerBits
