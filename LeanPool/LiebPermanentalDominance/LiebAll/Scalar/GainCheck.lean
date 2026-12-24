/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.RowBounds
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.LogSeries

/-! # Choosing a thinning probability and checking its gain -/

public section

namespace Lieb.Scalar
open Real Lieb.Frame Lieb.Phase

@[simp] theorem Frac.zero : (0:Frac).val = 0 := by simpa using Frac.val_lit 0
@[simp] theorem Frac.one : (1:Frac).val = 1 := by simpa using Frac.val_lit 1
@[simp] theorem Frac.two : (2:Frac).val = 2 := by simpa using Frac.val_lit 2
@[simp] theorem Frac.four : (4:Frac).val = 4 := by simpa using Frac.val_lit 4

/-- A rational lower estimate of the reciprocal integral at the specified grid point. -/
@[expose] def recip (a : ℕ) : Frac := ⟨pivot 0 a 256 (10^13) 350 0,10^13,by decide⟩

theorem recip_le (a : ℕ) (ha : 0 < a) : (recip a).val ≤ integral 0 1 (a/256) := by
  have h := reciprocal_bound 0 a 256 (10^13) 350 (u := a/256) (by positivity) (by decide)
    (by decide) (by push_cast; ring)
  simpa only [recip, Frac.val_mk, Nat.factorial_zero, Nat.cast_one, mul_one] using h

/-- The scalar gain lower estimate for a box and the selected trial numerator. -/
@[expose] def gainCheck (lo hi D : Frac) (a : ℕ) : Frac :=
  if a = 0 ∨ lo.num = 0 then
    2*D / (1+hi*hi) / (⟨578,1000,by decide⟩ : Frac).up
  else
    let u : Frac := ⟨a,256,by decide⟩
    2 / (1+hi*hi) * (D*lo/(lo+u*D)) * u * (recip a).down

theorem gainCheck_le {q y : ℝ} (hq : 0 < q) (hy : 0 < y) (lo hi D : Frac)
    (hl : lo.val ≤ q) (hh : q ≤ hi.val) (hd : 0 < D.val) (hD : D.val ≤ q * y) (a : ℕ) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      (gainCheck lo hi D a).val ≤ exp (log (retention q) + gain p y) := by
  have hh' := hq.trans_le hh
  have hb : 0 < (1 + hi * hi).val := by
    simp only [Frac.val_add, Frac.one, Frac.val_mul]
    positivity
  unfold gainCheck
  split
  · refine ⟨1, zero_le_one, le_rfl, le_trans ?_ (lower_unthinned hq hy hh hD)⟩
    let e : Frac := ⟨578,1000,by decide⟩
    have he : exp (578/1000) ≤ e.up.val := by
      have h := Frac.exp_up (x := e) (by decide +kernel)
      simpa only [e, Frac.val_mk, Nat.cast_ofNat] using h
    rw [Frac.val_div _ ((exp_pos _).trans_le he), Frac.val_div _ hb]
    simp only [Frac.val_mul, Frac.two, Frac.val_add, Frac.one, ← sq]
    exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) he
  · rename_i hn
    push Not at hn
    let u : Frac := ⟨a,256,by decide⟩
    have hu : 0 < u.val := Frac.pos_iff.mp (Nat.pos_of_ne_zero hn.1)
    have hl' : 0 < lo.val := Frac.pos_iff.mp (Nat.pos_of_ne_zero hn.2)
    have hu' : u.val = a/256 := by simp [u, Frac.val_mk]
    have ha : (recip a).val ≤ integral 0 1 u.val := by
      rw [hu']; exact recip_le a (Nat.pos_of_ne_zero hn.1)
    refine ⟨1 / (1+u.val*y), by positivity, div_le_one_of_le₀ (by nlinarith) (by positivity),
      le_trans ?_ (lower_thinned hq hy hh hd hD hu hl' hl ha)⟩
    have hb' : 0 < (lo + u*D).val := by rw [Frac.val_add, Frac.val_mul]; positivity
    change ((2 / (1+hi*hi)) * (D*lo/(lo+u*D)) * u * (recip a).down).val ≤ _
    rw [Frac.val_mul, Frac.val_mul, Frac.val_mul, Frac.val_div _ hb, Frac.val_div _ hb']
    simp only [Frac.val_mul, Frac.two, Frac.one, Frac.val_add, ← sq]
    gcongr
    exact Frac.down_exp _

end Lieb.Scalar
