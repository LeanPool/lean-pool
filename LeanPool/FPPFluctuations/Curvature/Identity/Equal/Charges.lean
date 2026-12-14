/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Equal.LagValues
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks

/-! Charges in the two problems give a common threshold for transferring options. -/

public section

namespace FPPCurvature

theorem equal_charge_add (a : Cls → ℝ) (b : ℝ) (J : Cls) :
    a J + equalClassCharge (b + a .A - a .B) J - a .A = equalClassCharge b J := by
  cases J <;> simp only [equalClassCharge] <;> ring

theorem equal_add_coe_lt_iff {x y : EReal} (c : ℝ) :
    x + (c : EReal) < y + (c : EReal) ↔ x < y := by
  simp only [lt_iff_not_ge, (EReal.addLECancellable_coe c).add_le_add_iff_right]

theorem equal_charge_transfer {x x' M M' V : EReal} {a : Cls → ℝ} {b bL : ℝ} {J : Cls}
    (hM : M' = M + (a J : EReal))
    (hV : V ≤ M + (equalClassCharge b J : EReal))
    (hx : x < M + ((4 * bL : ℝ) : EReal) ∨ x' < M' + ((4 * bL : ℝ) : EReal) →
      x' = x + (a J : EReal))
    (h : x + (equalClassCharge b J : EReal) < V + ((4 * bL : ℝ) : EReal) ∨
      x' + ((equalClassCharge (b + a .A - a .B) J - a .A : ℝ) : EReal) <
        V + ((4 * bL : ℝ) : EReal)) :
    x + (equalClassCharge b J : EReal) =
      x' + ((equalClassCharge (b + a .A - a .B) J - a .A : ℝ) : EReal) := by
  let c := equalClassCharge b J
  let c' := equalClassCharge (b + a .A - a .B) J - a .A
  have hc : a J + c' = c := by
    dsimp only [c, c']
    rw [← add_sub_assoc, equal_charge_add]
  have hleft : V + ((4 * bL : ℝ) : EReal) ≤
      (M + ((4 * bL : ℝ) : EReal)) + (c : EReal) := by
    rw [add_right_comm]
    exact add_le_add_left hV _
  have hright : V + ((4 * bL : ℝ) : EReal) ≤
      (M' + ((4 * bL : ℝ) : EReal)) + (c' : EReal) := by
    rw [hM, add_right_comm _ (a J : EReal), add_assoc, ← EReal.coe_add, hc]
    exact hleft
  have he := hx (h.imp
    (fun h => (equal_add_coe_lt_iff c).mp (h.trans_le hleft))
    (fun h => (equal_add_coe_lt_iff c').mp (h.trans_le hright)))
  change _ = x' + (c' : EReal)
  rw [he, add_assoc, ← EReal.coe_add, hc]

theorem equal_add_charge_lt_add_charge_iff {A B C : EReal} (hCt : C ≠ ⊤) (hCb : C ≠ ⊥)
    (b k : ℝ) :
    A + C + ((0 - k : ℝ) : EReal) < B + C + ((b - k : ℝ) : EReal) ↔ A < B + (b : EReal) := by
  rw [EReal.coe_sub, EReal.coe_sub, sub_eq_add_neg, sub_eq_add_neg, EReal.coe_zero, zero_add]
  rw [← add_assoc, add_right_comm B, add_assoc A]
  rw [add_assoc (B + (b : EReal)), ← EReal.coe_toReal hCt hCb, ← EReal.coe_neg,
    ← EReal.coe_add]
  exact equal_add_coe_lt_iff _

end FPPCurvature
