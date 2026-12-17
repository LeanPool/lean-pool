/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdSignedProjection

/-! # The same signed Taylor words feed the two Gaussian grid projections without
decoding an abstract integer, rational oracle, or uncharged general division. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource
/-- Apply the lower (up=false) or upper (true) projection; the quotient's nonzero
remainder increments only the upper endpoint. The last mask restores a common width. -/
def projectBits (w g : ℕ) (up : Bool) (p m d : List Bool) : EndpointWord :=
  let mag := clampTape w p m;
  let cap := compareWords mag.1 d true
  let sel := if up && !cap.1 then d else mag.1
  let a := List.replicate g false ++ sel
  let qr' := qr d a
  let nz := compareWords [] qr'.r false
  let k := plus qr'.q (if up && nz.1 then [true] else []) false
  ⟨k.1.take (g + 1), mag.2 + cap.2 + qr'.pay + nz.2 + k.2 + 8 * (w + g + 2)⟩
/-- A uniform gate and structural-work budget independent of all bit values. -/
def projectFee (w g : ℕ) : ℕ :=
  16 * (w + 1) + 6 * w + (w + (g + w) * (16 * (w + 2))) + 6 * w + 6 * (g + w + 1) +
    8 * (w + g + 2)
/-- The only possible discarded bits are exactly the final mask; when the endpoint is
known to be in [0,S] (as in the directed Gaussian bracket), no value is lost at all. -/
theorem projectBits_ok {w g : ℕ} {p m d : List Bool} (pw : p.length ≤ w) (mw : m.length ≤ w)
    (dw : d.length ≤ w) (dp : 0 < value d) (up : Bool) :
    let n : ℤ := (value p : ℤ) - value m;
    let S := 2 ^ g
    let tar := if up then upProject S n (value d) else lowProject S n (value d)
    let out := projectBits w g up p m d
    value out.bits = tar % 2 ^ (g + 1) ∧ out.bits.length ≤ g + 1 ∧ out.pay ≤ projectFee w g :=
  by
  let n : ℤ := (value p : ℤ) - value m; let S := 2 ^ g
  have nt : n.toNat = value p - value m := by dsimp [n]; omega
  let mag := clampTape w p m; obtain ⟨mv, ml, mg⟩ := clampTape_ok pw mw
  have valmag : value mag.1 = n.toNat := by rw [nt]; exact mv
  let c := compareWords mag.1 d true
  have cmp := compareWords_spec mag.1 d true
  have cle : c.1 = true ↔ n.toNat ≤ value d := by
    rw [cmp.1, valmag]; simp only [and_true]
    exact ⟨fun q => q.elim Nat.le_of_lt (fun hh => hh.le), lt_or_eq_of_le⟩
  have cg : c.2 ≤ 6 * w := by
    rw [show c.2 = _ from cmp.2]
    exact Nat.mul_le_mul_left _ (max_le ml dw)
  let sel := if up && !c.1 then d else mag.1
  have sw : sel.length ≤ w := by dsimp [sel]; split <;> assumption
  have sv : value sel = if up then min n.toNat (value d) else n.toNat :=
    by
    cases up
    · exact valmag
    · by_cases e : c.1 = true
      · have q := cle.mp e; simp [sel, e, min_eq_left q, valmag]
      · have q : value d ≤ n.toNat := le_of_lt (lt_of_not_ge (fun he => e (cle.mpr he)))
        simp [sel, e, min_eq_right q]
  let a := List.replicate g false ++ sel
  have av : value a = S * value sel := by simp [a, value_append, value_replicate_false, S]
  have aw : a.length ≤ g + w := by simpa [a] using sw
  let t := qr d a
  obtain ⟨qv, rv, tg⟩ := qr_div_mod d a dp
  obtain ⟨_, _, ql, rl, _⟩ := qr_ok d a dp
  let nz := compareWords [] t.r false
  have co := compareWords_spec [] t.r false
  have nonzero : nz.1 = true ↔ value a % value d ≠ 0 := by
    rw [co.1]
    change (0 < value t.r ∨ _) ↔ _; rw [show value t.r = _ from rv]; simp; omega
  have ng : nz.2 ≤ 6 * w := by
    rw [show nz.2 = _ from co.2]
    simp only [List.length_nil, Nat.zero_max]; exact Nat.mul_le_mul_left _ (rl.trans_le dw)
  let inc := if up && nz.1 then [true] else []
  have incw : inc.length ≤ 1 := by dsimp [inc]; split <;> decide
  have iv : value inc = (if up then (if value a % value d = 0 then 0 else 1) else 0) :=
    by
    cases up
    · rfl
    · by_cases e : value a % value d = 0
      · have hw : nz.1 = false := Bool.eq_false_iff.mpr (fun h => nonzero.mp h e)
        simp [inc, hw, e, value]
      · simp [inc, nonzero.mpr e, e, value]
  let k := plus t.q inc false
  obtain ⟨kv, _, kg⟩ := plus_spec t.q inc false
  have own : k.2 ≤ 6 * (g + w + 1) := by
    rw [show k.2 = _ from kg]
    exact
      Nat.mul_le_mul_left _
        (max_le (by change t.q.length ≤ _; rw [show t.q.length = _ from ql]; omega)
          (by omega))
  have v : value k.1 = (if up then upProject S n (value d) else lowProject S n (value d)) :=
    by
    change value k.1 = _ at kv
    rw [kv, show value t.q = _ from qv, iv]
    cases up
    · simp [lowProject, av, sv]
    · simp [upProject, ceil_from_rem _ _ dp, av, sv]
  change
    value (k.1.take (g + 1)) = _ ∧
      (k.1.take (g + 1)).length ≤ _ ∧ mag.2 + c.2 + t.pay + nz.2 + k.2 + _ ≤ _
  rw [mask_value, v]
  refine ⟨rfl, by simp, ?_⟩
  have tcost : t.pay ≤ w + (g + w) * (16 * (w + 2)) :=
    tg.trans (Nat.add_le_add dw (Nat.mul_le_mul aw (Nat.mul_le_mul_left _ (by omega))))
  dsimp only [projectFee]; change mag.2 ≤ _ at mg
  omega
end C200.Coding.InnerBits
