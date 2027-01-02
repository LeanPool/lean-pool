/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Forge.Extract
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Pocket bounds and fees of subobjects -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

theorem flipSum {I J : NSA.Obj.{0}} {G : Scale}
    (s : HFinset I) (t : HFinset J) [G.Light s] [G.Light t]
    (f : I → J → G.R) (hf : Legal f := by legal) :
    Scale.sumOn s (fun i => Scale.sumOn t (f i)) =
      Scale.sumOn t (fun j => Scale.sumOn s (fun i => f i j)) := by
  have a := Scale.sumOn_product s t (f:=fun p => f (ifst p) (isnd p)) (by legal)
  have b := Scale.sumOn_product t s (f:=fun p => f (isnd p) (ifst p)) (by legal)
  simp only [ifst_ipair, isnd_ipair] at a b
  rw [← a,← b]
  apply Scale.sumOn_bij (I:=I ×ᵢ J) (J:=J ×ᵢ I) (fun p => ipair (isnd p) (ifst p))
  · legal
  · standardize
    simp only [Finset.mem_product, and_imp, Prod.forall]
    intros
    exact ⟨‹_›,‹_›⟩
  · standardize; simp
  · standardize
    simp only [Finset.mem_product, Prod.exists, and_imp, Prod.forall, Prod.mk.injEq,
      ↓existsAndEq, true_and, exists_eq_right]
    intros
    exact ⟨‹_›,‹_›⟩
  · legal
  · simp

variable {z : Archive} {s : Slot}
variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

open scoped Classical in
/-- Junction fee: refund for entering loose cut, only counting payers. -/
def fee (s : Slot) (U : z.vf.space.Sub) (p : HPrime) :=
  if p ∈ z.vf.roof.pays then
    (z.main.sec z.vf.W.v).refund (z.vf.skin s) (z.vf.enter s) (z.vf.source z.vf.W.v U) ⊥ p
  else 0

open scoped Classical in
@[legal] theorem legal_fee : Legal (fee (z:=z)) := by unfold fee; legal

open scoped Classical in
theorem fee_nonneg (s : Slot) (U : z.vf.space.Sub) (p) :
    0 ≤ fee s U p := by
        unfold fee
        split
        · exact Curve.Bundle.refund_nonneg ..
        · exact le_rfl

open scoped Classical in
theorem sum_fee (s : Slot) (U : z.vf.space.Sub) :
    Scale.sumOn z.main.primes (fee s U) =
      Scale.sumOn z.vf.roof.pays
        ((z.main.sec z.vf.W.v).refund (z.vf.skin s) (z.vf.enter s)
          (z.vf.source z.vf.W.v U) ⊥) := by
  unfold fee
  apply Scale.sumOn_mask
  · legal
  · exact fun p => ⟨fun hp => ⟨((z.vf.pays_iff p).mp hp).1,hp⟩, And.right⟩
  · legal

open scoped Classical in
/-- Sum pocket over dial points. -/
def purse (Z : Core z) (s : Slot) (p : HPrime) :=
  Scale.sumOn dial.points (fun u => fee s (Z.cut u) p)

open scoped Classical in
@[legal] theorem legal_purse : Legal (purse (z:=z)) := by unfold purse; legal

open scoped Classical in
theorem purse_nonneg (Z : Core z) (s) (p) : 0 ≤ purse Z s p :=
  Scale.sumOn_nonneg _ (f:=fun u => fee s (Z.cut u) p) (by legal) (fun _ _ => fee_nonneg ..)

open scoped Classical in
/-- The quantity `Q 4150 * ((1+s.nu)*(s.mu+wickRatio)+s.self)`. -/
@[trop_unfold] def pocket (s : Slot) :=
  Q 4150 * ((1+s.nu)*(s.mu+wickRatio)+s.self)

namespace Kindled
variable (h : Kindled X Z)
include h

open scoped Classical in
theorem fee_le (s : Slot) (p) {u} (w : u ≤ dial.hi) :
    fee s (Z.cut u) p ≤ purse Z s p := by
  rw [← h.grid.ceil w]
  exact Scale.single_le_sumOn dial.points (by legal) (fun _ _ => fee_nonneg ..) (Grain.ceil_mem w)

open scoped Classical in
theorem budget_pair (hs : s.Good pin) (u) :
    -(z.vf.body s 0).d (((extract Z).Y s).cut u) ≤ z.main.G.res (allowance s) ∧
    Scale.sumOn z.main.primes (fee s (Z.cut u)) ≤ z.main.G.res (pocket s) := by
  rw [h.cutY hs]
  have a := fine z hs
  have e := SQ.Tight.loose_rebate a (h.clean.cut u)
  rw [← sum_fee] at e
  have n : 0 ≤ Scale.sumOn z.main.primes (fee s (Z.cut u)) :=
    Scale.sumOn_nonneg _ (f:=fee s (Z.cut u)) (by legal) (fun _ _ => fee_nonneg ..)
  let rhs := (spark + s.nu) * ((z.vf.debt (Z.cut u)).val + s.mu) +
    spark * (z.vf.debt (Z.cut u)).val
  have margin : rhs + z.vf.tax s + wickRatio ≤ pocket s := by
    xtrop +zetaDelta only [h.debt u]
  have mod : z.main.G.Mod (allowance s) ∧ z.main.G.Mod (pocket s) := by xtrop only [hs]
  have pos : 0 ≤ z.vf.tax s ∧ pocket s ≤ allowance s ∧
      0 < wickRatio ∧ pin.Mod wickRatio⁻¹ := by xtrop only []
  change _ ≤ₐ[_] rhs at e
  xrtrop -triggers only [e,n,margin,pos,pin_f z,pin_G z,
    Scale.res_approx mod.1,Scale.res_approx mod.2,
    z.vf.body_upper a z.vf.f.mod_zero (z.vf.loose s (Z.cut u))]

open scoped Classical in
theorem sum_purse (hs : s.Good pin) :
    Scale.sumOn z.main.primes (purse Z s) ≤ z.main.G.res (allowance s) := by
  unfold purse
  rw [flipSum z.main.primes dial.points (fun p u => fee s (Z.cut u) p)]
  refine le_trans (b:=Scale.sumOn dial.points fun _ => z.main.G.res (pocket s)) ?_ ?_
  · apply Scale.sumOn_mono
    · legal
    · legal
    · exact fun u _ => (h.budget_pair hs u).2
  rw [Scale.sumOn_const dial.points (z.main.G.res (pocket s))]
  rw [← HFinset.hcard_sub]
  change z.main.G.res (dial.card : ℝˢ) * _ ≤ _
  have p : 0 ≤ (dial.card : ℝˢ) := by standardize; positivity
  xrtrop (effort := 2000000) only [dial_card,p,hs]

end Kindled

end OAI.NumberTheory.RankCircuits.VF.Forge
