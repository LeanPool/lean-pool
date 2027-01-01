/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Drift
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Spark interaction terms and flash payoffs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
section
variable (k)

open scoped Classical in
/-- The inverse of the residue of `k.J.v`. -/
def wick := (z.G.res k.J.v)⁻¹

open scoped Classical in
theorem wick_bounds :
    0 < k.wick.val ∧ k.T.Tiny k.wick.val ∧ k.J.Mod k.wick.val⁻¹ := by
  unfold wick; xrtrop

open scoped Classical in
/-- The quantity `2 * wick * leak P Q * leak Q P`. -/
def spark (P Q : k.space.Sub) := 2 * k.wick * P.leak Q * Q.leak P

open scoped Classical in
@[legal] theorem legal_spark : Legal k.spark := by unfold spark; legal

open scoped Classical in
theorem spark_nonneg (P Q) : 0 ≤ k.spark P Q := by unfold spark; xrtrop only [k.wick_bounds]

variable {k}

open scoped Classical in
theorem spark_fixed {P} (h : ∀ d : k.Drift, k.spark (d.act P) P ≤ₐ[k.J.v] 0) :
    k.Fixed P := by
  refine Drift.of_invariant fun d => Sub.leAt_eye.mpr ?_
  unfold spark at h
  xrtrop only [k.wick_bounds, h d,delta_formula (d.act P) P,d.dim_act P]

open scoped Classical in
/-- Within grade-with-rebate validity. -/
@[trop_unfold] def Safe (k : Setup z) (P : k.space.Sub) := z.r.Mod (k.sky.d P)

open scoped Classical in
theorem Safe.act {P} (p : k.Safe P) (d : k.Drift) : k.Safe (d.act P) := by
  xtrop only [p,d.sky P]

open scoped Classical in
theorem Regular.safe {Z C} (h : k.Regular C Z) : k.Safe Z := by
  xtrop only [h.mod_d,k.sky_d Z]

end

namespace Bank
variable (b : Bank k I)

open scoped Classical in
/-- The payment `b.pay M c P` plus `wick * dim P ^ 2`. -/
def flash (M : b.Masks) (c : z.G.R) (P : k.space.Sub) :=
  b.pay M c P + k.wick * P.dim ^ 2

section

open scoped Classical in
@[legal] theorem legal_flash : Legal b.flash := by unfold flash; legal

open scoped Classical in
theorem flash_bot (M c) : b.flash M c ⊥ = 0 := by rw [flash, b.pay_bot]; simp

open scoped Classical in
theorem flash_pay (M c P) : b.flash M c P =ₐ[k.T.v] b.pay M c P := by
  unfold flash; xrtrop only [k.wick_bounds,k.dim_space]

variable {b} {M N : b.Masks} {S : Finset I} {c e : z.G.R}

open scoped Classical in
theorem flash_sort (h : b.Support S M) (le : M ≤ N) (tilt : c ≤ e)
    {P Q} (p : k.Safe P) (q : k.Safe Q) :
    (b.flash M c P + b.flash N e Q + k.spark P Q).val ≤ₐ[k.J.v]
      (b.flash M c (P ⊓ Q) + b.flash N e (P ⊔ Q)).val := by
  have id : k.wick * P.dim ^ 2 + k.wick * Q.dim ^ 2 + k.spark P Q =
      k.wick * (P ⊓ Q).dim ^ 2 + k.wick * (P ⊔ Q).dim ^ 2 := by
    rw [spark, Sub.leak_eq, Sub.leak_eq, sup_comm Q,
        show (P ⊓ Q).dim = P.dim + Q.dim - (P ⊔ Q).dim by
          cash only [P.dim_inf_add_sup Q]]
    ring
  unfold flash
  xrtrop -triggers (tier := 0) only [id, pay_sort h le tilt p q]

end

open scoped Classical in
theorem pay_sky {c : z.G.R} (hc : k.T.Mod c) (M P) :
    k.T.Mod (b.pay M c P - k.sky.d P) := by
  unfold pay
  have t : k.T.Mod (∑ i, b.charge M P i).val := by
    vfocus_sum; exact b.mod_charge M P
  xrtrop only [hc,t,k.dim_space]

open scoped Classical in
theorem flash_sky {c : z.G.R} (hc : k.T.Mod c) (M P) :
    k.T.Mod (b.flash M c P - k.sky.d P) := by
  xrtrop only [b.pay_sky hc M P,b.flash_pay M c P]

variable {b} {M : b.Masks} {S : Finset I}

open scoped Classical in
theorem flash_drift (h : b.Support S M) (q : b.Quiet M) (c)
    {P} (p : k.Safe P) (d : k.Drift) :
    (2 * b.flash M c P + k.spark (d.act P) P).val ≤ₐ[k.J.v]
      (b.flash M c (d.act P ⊓ P) + b.flash M c (d.act P ⊔ P)).val := by
  have a : b.flash M c (d.act P) =ₐ[k.J.v] b.flash M c P := by
    unfold flash
    rw [d.dim_act]
    xrtrop -triggers only [q.pay d c P]
  xrtrop -triggers only [flash_sort h le_rfl (le_refl c) (p.act d) p, a]

end Bank

end OAI.NumberTheory.RankCircuits.SQ.Setup
