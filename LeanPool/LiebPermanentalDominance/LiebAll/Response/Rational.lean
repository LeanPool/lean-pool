/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Limit

/-! # Rational enclosures for the scalar response -/

public section

namespace Lieb.Response
namespace Bound
open Real Scalar

/-- A rational lower bound on the exponential decay at the argument. -/
@[expose] def lower (x : Frac) : Frac := if x.valid then 1/x.up else 0
/-- A rational upper bound on the exponential decay at the argument. -/
@[expose] def upper (x : Frac) : Frac := if 0 < x.down.num then 1/x.down else 1

theorem lower_le (x : Frac) : (lower x).val ≤ exp (-x.val) := by
  unfold lower
  split
  · rename_i h
    have hx := Frac.exp_up h
    rw [Frac.val_div _ ((exp_pos _).trans_le hx), Frac.one, exp_neg, one_div]
    exact one_div_le_one_div_of_le (exp_pos _) hx |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le
  · simpa only [Frac.zero] using (exp_pos (-x.val)).le

theorem upper_ge (x : Frac) : exp (-x.val) ≤ (upper x).val := by
  unfold upper
  split
  · rename_i h
    have hp := Frac.pos_iff.mp h
    rw [Frac.val_div _ hp, Frac.one, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hp (Frac.down_exp x)
  · rw [Frac.one, exp_le_one_iff]
    exact neg_nonpos.mpr x.nonneg

theorem sub_max (x y : Frac) : (x-y).val = max (x.val-y.val) 0 := by
  rcases le_total y.val x.val with h|h
  · rw [Frac.val_sub h, max_eq_left (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have hh : x.num*y.den ≤ y.num*x.den := of_decide_eq_true (Frac.le_iff.mpr h)
    change (((x.num*y.den-y.num*x.den : ℕ) : ℝ) / ((x.den*y.den : ℕ) : ℝ)) = 0
    rw [Nat.sub_eq_zero_of_le hh, Nat.cast_zero, zero_div]

/-- The lower reciprocal-integral estimate with a recurrence depth chosen according to the
argument. -/
@[expose] def reciprocal (x : Frac) : Frac :=
  let depth := if x.le ⟨2,25,by decide⟩ then 128 else if x.le ⟨1,3,by decide⟩ then 48 else 12
  ⟨pivot 0 x.num x.den (10^13) depth 0,10^13,by decide⟩

theorem reciprocal_le {x : Frac} (hx : 0 < x.val) :
    (reciprocal x).val ≤ Scalar.integral 0 1 x.val := by
  have he : (x.den:ℝ)*x.val = x.num := mul_div_cancel₀ _ (Frac.den_pos x).ne'
  have h (d : ℕ) := reciprocal_bound 0 x.num x.den (10^13) d hx x.pos (by decide) he
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one] at h
  exact h _

/-- The exact integrated quadratic response contribution at the given scale. -/
@[expose] def quad (s u : Frac) : Frac :=
  ⟨303,1000,by decide⟩ * s + ⟨21,1000,by decide⟩ * (s*s) +
    (⟨303,1000,by decide⟩ + ⟨42,1000,by decide⟩ * (s+u)) * u

theorem quad_eq (s u : Frac) : (quad s u).val = Response.quad s.val u.val := by
  simp only [quad, Response.quad, sq, Frac.val_add, Frac.val_mul, Frac.val_mk, Nat.cast_ofNat]

/-- The lower response mass estimate combining the quadratic and logarithmic portions. -/
@[expose] def mass (u c : Frac) : Frac :=
  let s := (3*c).min 2
  quad s u * lower (s/u) + reciprocal (2/u) * lower (2/u) -
    (c * upper (s/u) + (quad 2 u - ⟨69,100,by decide⟩) * upper (2/u))

theorem mass_le (u c : Frac) (hu : 0 < u.val) : (mass u c).val ≤ ψ c.val u.val := by
  let s := ((3 : Frac)*c).min 2
  have hs : s.val ≤ 2 := by rw [show s = _ from rfl, Frac.val_min, Frac.two]; exact min_le_right _ _
  have h := ψ_lower hu c.nonneg s.nonneg hs
  rw [← quad_eq, ← Frac.two, ← quad_eq, Frac.two] at h
  have hq : 69/100 ≤ (quad 2 u).val := by
    rw [quad_eq, Frac.two, Response.quad]
    nlinarith [u.nonneg]
  have he : (⟨69,100,by decide⟩ : Frac).val = 69/100 := by norm_num [Frac.val_mk]
  have hr : 0 < (2/u).val := by rw [Frac.val_div _ hu, Frac.two]; positivity
  have hr' := reciprocal_le hr
  have h₁ := lower_le (s/u)
  have h₂ := lower_le (2/u)
  have h₃ := upper_ge (s/u)
  have h₄ := upper_ge (2/u)
  rw [Frac.val_div _ hu, Frac.two] at hr' h₂ h₄
  rw [Frac.val_div _ hu] at h₁ h₃
  unfold mass
  rw [sub_max, Frac.val_add, Frac.val_add, Frac.val_mul, Frac.val_mul, Frac.val_mul,
    Frac.val_mul, Frac.val_sub (he.le.trans hq), he]
  refine max_le ?_ (ψ_nonneg _ _)
  have hA := mul_le_mul_of_nonneg_left h₁ (quad s u).nonneg
  have hB := mul_le_mul hr' h₂ (lower (2/u)).nonneg (Scalar.integral_nonneg _ _ (by positivity))
  have hC := mul_le_mul_of_nonneg_left h₃ c.nonneg
  have hD := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hq)
  unfold s at *
  linarith

end Bound

end Lieb.Response
