/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Grid

/-! # Soundness of the rounded signed correction -/

public section
namespace Lieb.Shift
open Scalar

theorem trunc_lo (x : Frac) : (truncate x : ℝ) ≤ 1000000000*x.val := by
  refine (floor_div _ _).trans_eq ?_
  rw [Nat.cast_mul, Frac.val, mul_div_assoc]
  norm_num

theorem trunc_hi (x : Frac) : 1000000000*x.val ≤ ((truncate x + 1 : ℕ) : ℝ) := by
  rw [Frac.val, ← mul_div_assoc, div_le_iff₀ x.den_pos]
  have h := Nat.lt_mul_div_succ (1000000000*x.num) x.pos
  unfold truncate
  rw [mul_comm x.den] at h
  exact_mod_cast h.le

/-- The signed difference decoded from its scaled positive and negative parts. -/
@[expose] noncomputable def Diff.val (d : Diff) := ((d.p:ℝ)-d.q)/1000000000

theorem enclosure (x y z : Frac) :
    -(x.val-y.val) ≤ (radius x y z).val ∧ z.val-y.val ≤ (radius x y z).val := by
  have aux (p q : Frac) : p.val - q.val ≤ (p-q).val := by
    rcases le_total q.val p.val with h|h
    · rw [Frac.val_sub h]
    · exact (sub_nonpos.mpr h).trans (Frac.nonneg _)
  unfold radius
  rw [neg_sub]
  split
  · rename_i h
    exact ⟨(aux y x).trans (Frac.le_iff.mp h), aux z y⟩
  · rename_i h
    exact ⟨aux y x, (aux z y).trans (le_of_not_ge (mt Frac.le_iff.mpr h))⟩

theorem Cell.bin {c : Cell} (hc : c.Regular) (a b H : Frac)
    (h : c.test b H = true) (r : ℝ) (ha : a.val ≤ r) (hb : r ≤ b.val) :
    c.Allowed r (c.error a b H).val := by
  rw [test, Bool.and_eq_true, Frac.le_iff, Frac.le_iff] at h
  have ht : c.t.val ≤ (1:Frac).val := by rw [Frac.one]; exact hc.1.le
  obtain ⟨hh,h⟩ := h
  simp only [Frac.val_add, Frac.val_mul, Frac.val_sub ht, Frac.val_sub hh, Frac.one] at h
  let X := H+c.s*a
  let Y := c.B+c.s
  let J := radius X Y (H+c.s*b)
  let W := 1-c.t+c.t*a+c.U*H
  have hw : 0 < W.val := by
    simp only [W, Frac.val_add, Frac.val_mul, Frac.val_sub ht, Frac.one]
    have := sub_pos.mpr hc.1
    have := c.t.nonneg
    have := a.nonneg
    have := c.U.nonneg
    have := H.nonneg
    positivity
  obtain ⟨h₁,h₂⟩ := enclosure X Y (H+c.s*b)
  refine local_lower hc a.nonneg ha hb H.nonneg hh h (J := J.val) ?_ ?_ ?_
  · simpa only [X,Y,Frac.val_add,Frac.val_mul] using h₁
  · simpa only [X,Y,Frac.val_add,Frac.val_mul] using h₂
  let Q := Y + c.U*(J*J)/W
  change ((truncate X:ℝ) - ((truncate Q + 1 : ℕ):ℝ))/1000000000 ≤ _
  have hq : Q.val = c.B.val+c.s.val + c.U.val * J.val^2 /
      (1-c.t.val+c.t.val*a.val+c.U.val*H.val) := by
    simp only [Q, Frac.val_add, Frac.val_div _ hw, Y, W, Frac.val_mul,
      Frac.val_sub ht, Frac.one, sq]
  rw [← hq, div_le_iff₀ (by norm_num : (0:ℝ) < 1000000000)]
  have hx : X.val = H.val+c.s.val*a.val := by simp [X]
  linarith only [trunc_lo X, trunc_hi Q, hx]

end Lieb.Shift
