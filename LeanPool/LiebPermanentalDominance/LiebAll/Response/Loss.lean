/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Rational

/-! # Rational upper bounds on the loss of retention -/

public section

namespace Lieb.Response
namespace Bound
open Real Scalar

/-- The rational retention constant in the truncated response loss. -/
@[expose] def retained : Frac := ⟨51,100,by decide⟩

/-- The affine cutoff for the response loss as a function of the slope. -/
@[expose] def cutoff (q : Frac) : Frac := ⟨12,5,by decide⟩ - 4*retained*q

/-- The exact rational expression used to bound the truncated loss. -/
@[expose] def loss (q u : Frac) : Frac :=
  let s := cutoff q
  if s.le 2 then
    let diff := upper (s/u) - lower (2/u)
    retained.min ((u * diff / 4 + upper (2/u) / 10) / q)
  else retained

theorem retained_eq : retained.val = D := by norm_num [retained, D, Frac.val_mk]

theorem cutoff_eq {q : Frac} (hq : q.val ≤ 1) :
    (cutoff q).val = 12/5 - 4*D*q.val := by
  have he : (⟨12,5,by decide⟩ : Frac).val = 12/5 := by norm_num [Frac.val_mk]
  have hh : (4*retained*q).val ≤ 12/5 := by
    simp only [Frac.val_mul, Frac.four, retained_eq, D]
    linarith
  rw [cutoff, Frac.val_sub (hh.trans he.ge), he, Frac.val_mul, Frac.val_mul,
    Frac.four, retained_eq]

theorem loss_ge {q u : Frac} (hq : 0 < q.val) (hh : q.val ≤ 1) (hu : 0 < u.val) :
    Δ q.val u.val ≤ (loss q u).val := by
  have h := Δ_le hq u.val
  simp only [loss]
  split
  · rename_i hs
    rw [Frac.val_min, retained_eq]
    apply le_min h
    have hs' : (cutoff q).val ≤ 2 := by simpa only [Frac.two] using Frac.le_iff.mp hs
    refine (Δ_upper hu hq (cutoff q).nonneg hs' (cutoff_eq hh)).trans ?_
    have h₁ := upper_ge (cutoff q/u)
    have h₂ := lower_le (2/u)
    have h₃ := upper_ge (2/u)
    rw [Frac.val_div _ hu] at h₁
    rw [Frac.val_div _ hu, Frac.two] at h₂ h₃
    have ht : (10 : Frac).val = 10 := by simpa only [Nat.cast_ofNat] using Frac.val_lit 10
    rw [Frac.val_div _ hq, Frac.val_add,
      Frac.val_div _ (show 0 < (4 : Frac).val by rw [Frac.four]; norm_num),
      Frac.val_div _ (show 0 < (10 : Frac).val by rw [ht]; norm_num),
      Frac.val_mul, sub_max, ht, Frac.four]
    have hd := (sub_le_sub h₁ h₂).trans (le_max_left _ 0)
    gcongr
  · rwa [retained_eq]

end Bound

end Lieb.Response
