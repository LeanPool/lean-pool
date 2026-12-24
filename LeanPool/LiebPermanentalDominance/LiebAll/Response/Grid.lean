/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Box

/-! # Uniform meshes in the shift and retention parameters -/

public section

namespace Lieb.Response
namespace Bound
open Scalar

/-- The ith grid endpoint for the response argument. -/
@[expose] def shift (i : ℕ) : Frac := ⟨3072+134*i,512000,by decide⟩
/-- The ith grid endpoint for the slope parameter. -/
@[expose] def weight (i : ℕ) : Frac := ⟨512+24*i,12800,by decide⟩
/-- The rational threshold on the argument-weight product at a specified slope. -/
@[expose] def budget (q : Frac) : Frac := ⟨59,100,by decide⟩ - ⟨45,100,by decide⟩*q

/-- The grid box for the initial comparison at unit slope. -/
@[expose] def first (i : ℕ) : Box :=
  ⟨shift i, shift (i+1), 1, 1, shift (i+1)⟩

/-- The grid box for the slope interval determined by i. -/
@[expose] def second (i : ℕ) : Box :=
  let l := weight i
  let h := weight (i+1)
  ⟨budget h/h, budget l/l, l, h, budget l⟩

variable {q x : ℝ}

theorem budget_eq {q : Frac} (h : q.val ≤ 1) : (budget q).val = w q.val := by
  have hlo : (⟨45,100,by decide⟩ : Frac).val = 45/100 := by norm_num [Frac.val_mk]
  have hhi : (⟨59,100,by decide⟩ : Frac).val = 59/100 := by norm_num [Frac.val_mk]
  have hq : ((⟨45,100,by decide⟩ : Frac)*q).val ≤ (⟨59,100,by decide⟩ : Frac).val := by
    rw [Frac.val_mul,hlo,hhi]
    linarith
  rw [budget, Frac.val_sub hq, Frac.val_mul, hlo,hhi,w]
  ring

theorem first_contains (i : ℕ) (hl : (shift i).val ≤ x) (hu : x ≤ (shift (i + 1)).val) :
    (first i).Contains x 1 := by
  have hp : 0 < (shift i).val := Frac.pos_iff.mp (by simp [shift])
  unfold first
  exact ⟨hp, hl, hu, Frac.one.symm ▸ one_pos, Frac.one.le, Frac.one.ge, Frac.one.le, by simpa⟩

theorem second_contains {i : ℕ} (hi : i < 512) (hl : (weight i).val ≤ q)
    (hu : q ≤ (weight (i + 1)).val) (he : x * q = w q) :
    (second i).Contains x q := by
  have hp : 0 < (weight i).val := Frac.pos_iff.mp (by simp [weight])
  have hq := hp.trans_le hl
  have hr := hq.trans_le hu
  have hv : (weight (i+1)).val ≤ 1 := by
    have h : (weight (i+1)).le 1 = true := by
      apply decide_eq_true
      change (512+24*(i+1))*1 ≤ 1*12800
      omega
    exact (Frac.le_iff.mp h).trans_eq Frac.one
  have hw := w_pos hv
  have hx := pos_of_mul_pos_left (he.symm ▸ w_pos (hu.trans hv) : 0 < x*q) hq.le
  have hB := budget_eq hv
  have hA := budget_eq (hl.trans (hu.trans hv))
  have hC : (budget (weight (i+1))/weight (i+1)).val = w (weight (i+1)).val / (weight (i+1)).val :=
    by rw [Frac.val_div _ hr,hB]
  have hD : (budget (weight i)/weight i).val = w (weight i).val / (weight i).val :=
    by rw [Frac.val_div _ hp,hA]
  refine ⟨?_, ?_, ?_, hp, hl, hu, hv, ?_⟩
  · exact hC.symm ▸ div_pos hw hr
  · exact hC.le.trans ((div_le_iff₀ hr).mpr ((w_anti hu).trans (he.ge.trans
      (mul_le_mul_of_nonneg_left hu hx.le))))
  · exact (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hl hx.le).trans
      (he.le.trans (w_anti hl))) |>.trans hD.ge
  · exact he.le.trans ((w_anti hl).trans_eq hA.symm)

theorem bracket (f : ℕ → Frac) {n : ℕ} (hn : 0 < n) (hl : (f 0).val ≤ x)
    (hu : x ≤ (f n).val) : ∃ i < n, (f i).val ≤ x ∧ x ≤ (f (i+1)).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : (f n).val ≤ x
    · exact ⟨n, Nat.lt_succ_self n, h, hu⟩
    have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact h hl)
    obtain ⟨i,hi,hi'⟩ := ih hn' (le_of_not_ge h)
    exact ⟨i, by omega, hi'⟩

end Bound

end Lieb.Response
