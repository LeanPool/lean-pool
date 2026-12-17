/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Grid
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Exponential gains and retained slopes on each shift interval -/

public section
namespace Lieb.Shift
open Scalar Real
namespace Cell

/-- The rational endpoint inequality relating the response slope and correction. -/
@[expose] def endpointTest (c : Cell) (x e : Frac) :=
  (x*c.s + (⟨3,5,by decide⟩ : Frac)*(1+c.B*x) + c.B*e*e/4).le
    (c.t + (1+c.B*x)*x/4)

/-- Checks the cell's parameter inequalities and the endpoint conditions for calibration. -/
@[expose] def good (c : Cell) :=
  decide (c.t.num < c.t.den) && (c.U*c.s).le c.t && c.B.le (7*c.s) &&
  decide (0 < c.U.num) && (poly c.U).valid && (poly c.U).up.le (1+c.B*c.U) &&
  c.endpointTest c.l 0 && c.endpointTest c.U (c.U-c.l)

variable {c : Cell} {u : ℝ}

theorem endpoint_sound {x e : Frac} (h : c.endpointTest x e = true) :
    (1+c.B.val*x.val)*(3/5-x.val/4) + c.B.val*e.val^2/4 ≤ c.slope x.val := by
  rw [endpointTest,Frac.le_iff] at h
  have hp : 0 < (4:Frac).val := by norm_num
  simp only [Frac.val_add, Frac.val_div _ hp, Frac.val_mul, Frac.val_mk, Frac.one, Frac.four] at h
  push_cast at h
  unfold slope
  linarith

theorem regular (h : c.good = true) : c.Regular := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, Frac.le_iff, Frac.val_mul] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  refine ⟨(div_lt_one c.t.den_pos).mpr (by exact_mod_cast h₁), h₂, ?_⟩
  simpa [Frac.val_lit 7] using h₃

theorem slope_le (h : c.good = true) (hl : c.l.val ≤ u) (hu : u ≤ c.U.val) :
    (1+c.B.val*u)*(3/5-u/4) ≤ c.slope u := by
  simp only [good, Bool.and_eq_true] at h
  have h₁ := endpoint_sound h.1.2
  have h₂ := endpoint_sound h.2
  rw [Frac.zero] at h₁
  rw [Frac.val_sub (hl.trans hu)] at h₂
  unfold slope at *
  rcases (hl.trans hu).eq_or_lt with he|he
  · rw [← hl.antisymm (hu.trans_eq he.symm)]
    linarith
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  have := c.B.nonneg
  linear_combination (c.U.val-u) * h₁ + (u-c.l.val) * h₂ +
    ((c.U.val-c.l.val)*c.B.val/4) * (sq_nonneg (u-c.l.val))

theorem gain (h : c.good = true) (hl : 0 ≤ u) (hu : u ≤ c.U.val) :
    exp (303/1000*u+21/1000*u^2) ≤ 1+c.B.val*u := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, Frac.le_iff] at h
  have hp := Frac.pos_iff.mp h.1.1.1.1.2
  have he := (Frac.exp_up h.1.1.1.2).trans h.1.1.2
  simp only [poly, Frac.val_mul, Frac.val_add, Frac.val_mk, Frac.one] at he
  push_cast at he
  let v := u/c.U.val
  have hv : 0 ≤ v := div_nonneg hl hp.le
  have hv' : 0 ≤ 1-v := sub_nonneg.mpr (div_le_one_of_le₀ hu hp.le)
  have hmul : v*c.U.val = u := div_mul_cancel₀ _ hp.ne'
  have hh := convexOn_exp.2 (Set.mem_univ ((303/1000+21/1000*c.U.val)*c.U.val))
    (Set.mem_univ 0) hv hv' (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hh
  refine le_trans (exp_le_exp.mpr ?_) (hh.trans ?_)
  · rw [mul_left_comm,hmul]
    nlinarith
  · linear_combination v * he + c.B.val * hmul

end Cell
end Lieb.Shift
