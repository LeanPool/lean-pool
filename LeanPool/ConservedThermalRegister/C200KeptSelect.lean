/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200KeptScans

/-! # Gate-metered select through the same retained bitmap as stable rank -/

@[expose] public section

namespace C200.Coding.InnerBits.Maps
/-- Return the label of the requested retained index, or the fixed default on exhaustion.
The decrement and zero test are evaluated by actual Boolean gate programs. -/
def select {V : Type} (h t : ℕ) (flag : V → Bool) (label : V → List Bool)
    (fallback : List Bool) : List V → List Bool → EndpointWord
  | [], _ => ⟨fallback, t + 1⟩
  | a :: as, k =>
    if flag a then
      let eq := compareWords k [] true
      if eq.1 then ⟨label a, eq.2 + t + 3⟩
      else
        let d := clampTape h k [true]
        let r := select h t flag label fallback as d.1
        ⟨r.bits, eq.2 + d.2 + r.pay + 2 * h + t + 4⟩
    else
      let r := select h t flag label fallback as k;
      ⟨r.bits, r.pay + 2⟩
/--
Semantic lookup in a stable filtered list, including the fallback case with no valid index;
gate meter is linear in the input list length and the counter/output word widths. -/
theorem select_ok {V : Type} (h t : ℕ) (h₀ : 0 < h) (flag : V → Bool) (label : V → List Bool)
    (fallback : List Bool) (as : List V) (k : List Bool) (kw : k.length ≤ h) :
    let r := select h t flag label fallback as k
    r.bits = (((as.filter flag)[value k]?).map label).getD fallback ∧
      r.pay ≤ t + 1 + as.length * (24 * h + t + 20) :=
  by
  induction as generalizing k with
  | nil => simp [select]
  | cons a as ih =>
    have e := compareWords_spec k [] true
    have zero : (compareWords k [] true).1 = true ↔ value k = 0 := by rw [e.1]; simp [value]
    have fee : (compareWords k [] true).2 ≤ 6 * h := by rw [e.2]; simp; omega
    by_cases f : flag a = true
    · simp only [select, f, ite_true, List.filter_cons_of_pos f, List.length_cons]
      by_cases z : (compareWords k [] true).1 = true
      · rw [ite_eq_left z, zero.mp z]
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, true_and]
        rw [Nat.add_mul]; omega
      · rw [ite_eq_right z]
        have pos : 0 < value k := Nat.pos_of_ne_zero (fun s => z (zero.mpr s))
        have dr := clampTape_ok kw (show [true].length ≤ h from h₀)
        have v : value (clampTape h k [true]).1 = value k - 1 := by simpa [value] using dr.1
        have sz := dr.2.1
        obtain ⟨rv, rc⟩ := ih _ sz
        constructor
        · rw [rv, v];
          conv_rhs => rw [show value k = (value k - 1) + 1 by omega, List.getElem?_cons_succ]
        · dsimp only; rw [Nat.add_mul]; have := dr.2.2; omega
    · simp only [select, Bool.eq_false_iff.mpr f, Bool.false_eq_true, ite_false,
        List.filter_cons_of_neg f, List.length_cons]
      obtain ⟨v, c⟩ := ih _ kw; exact ⟨v, by rw [Nat.add_mul]; omega⟩
end C200.Coding.InnerBits.Maps
