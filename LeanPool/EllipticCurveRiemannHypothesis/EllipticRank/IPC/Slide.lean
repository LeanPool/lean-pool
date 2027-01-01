/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Beam
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.LEX.Skim
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Pay

/-! # Tap bounds for components of signals -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

section

variable {g : Grid} {α β : Shape g}
    {a : E.Ω → (α.prod β).Label} {x : E.Ω → α.Label} {y : E.Ω → β.Label}
    {X : Exact E.Ω} {d : ℝ}

open scoped Classical in
lemma tap_left (h : tap a d ≤ X) : tap (left a) d ≤ X :=
  Test.exact_le.mpr fun _ _ t => funext fun r => by unfold left; rw [t.eq h]
open scoped Classical in
lemma tap_right (h : tap a d ≤ X) : tap (right a) d ≤ X :=
  Test.exact_le.mpr fun _ _ t => funext fun r => by unfold right; rw [t.eq h]
open scoped Classical in
lemma tap_zip (l : tap x d ≤ X) (r : tap y d ≤ X) : tap (zip x y) d ≤ X :=
  Test.exact_le.mpr fun _ _ t => funext fun _ => by unfold zip; rw [t.eq l,t.eq r]
open scoped Classical in
lemma of_zip_left (y : E.Ω → β.Label) (h : tap (zip x y) d ≤ X) : tap x d ≤ X :=
  tap_left h
open scoped Classical in
lemma of_zip_right (x : E.Ω → α.Label) (h : tap (zip x y) d ≤ X) : tap y d ≤ X :=
  tap_right h
open scoped Classical in
lemma tap_zero : tap (0 : E.Ω → α.Label) d ≤ X :=
  Test.exact_le.mpr fun _ _ _ => rfl

end

variable {α : Shape P.g} {T : D.Stage}

open scoped Classical in
lemma err_nn (s : P.W.Slot) : 0 ≤ werr s := by
  cases s with
  | key k => exact k.stamp.nn
  | aux => simp only [werr]; pay

open scoped Classical in
lemma we_nn (a : Bundle P.W α) : 0 ≤ we a := Finset.sum_nonneg fun _ _ => err_nn _

namespace Stage

open scoped Classical in
lemma Sound.slide_many (g : T.Sound) {a} (m : a ⊆ T.box) {d : ℝ} (h : |d| ≤ 1) :
    T.τ.Bid none (T.base a + tray a d) (∑ x ∈ a, (d * wrate x.slot + werr x.slot)) := by
  induction a using Finset.induction_on with
  | empty =>
    have z : T.τ.p T.foot = 0 := by simpa using g.good.zero
    simpa [z] using g.good.bid
  | @insert x a n ih =>
    obtain ⟨j,k⟩ := Finset.insert_subset_iff.mp m
    have b := (g.slide j d).bid.mono (g.linear x j d h)
    rw [Finset.sum_insert n]
    refine b.stitch (ih k) (.add (.retain_plain ?_ ?_) (.sum ?_))
    · exact (T.base_le_base (by simp)).trans Test.fst_le
    · rw [base_stamp]
      exact (T.base_le_base (by simp)).trans Test.fst_le
    · intro y i
      rcases Finset.mem_insert.mp i with rfl|p
      · exact .tap d 0 Test.snd_le ((T.in_base j n).trans Test.fst_le) (by simp)
      exact .tap 0 d ((T.in_base (k p) (by simp; grind)).trans Test.fst_le)
        ((in_tray p d).trans Test.snd_le) (by simp)

end Stage
namespace Draw
variable (a : Bundle P.W α) (x : D.Draw a.slots)

open scoped Classical in
lemma at_zero (m : x.box ⊆ T.box) : tap (x.beam a) ≤ T.foot :=
  (x.tray_to_beam a 0).trans ((tray_mono m _).trans Test.snd_le)

open scoped Classical in
lemma at_side (m : x.box ⊆ T.box) {s} (d : Disjoint x.box s) :
    tap (x.beam a) ≤ T.base s :=
  (x.tray_to_beam a 0).trans (by rw [← T.base_union m d.symm]; exact Test.snd_le)

open scoped Classical in
lemma reset (m : x.box ⊆ T.box) : T.foot ≤ T.base x.box + tap (x.beam a) := by
  rw [← T.restore m]
  exact add_le_add le_rfl (x.beam_to_tray a 0)

open scoped Classical in
lemma slide_good (g : T.Safe) (m : x.box ⊆ T.box) (d) :
    T.τ.Good (T.base x.box + tap (x.beam a) d) :=
  g.good.transfer (.blind (by
    simpa [tap] using Test.both (T.base_le x.box) (x.at_zero a m)))
    (.blind (by simpa [tap] using x.reset a m))

open scoped Classical in
lemma slide (g : T.Sound) (m : x.box ⊆ T.box) {d : ℝ} (h : |d| ≤ 1) :
    T.τ.Bid none (T.base x.box + tap (x.beam a) d) (d * wr a + we a) := by
  have b := g.slide_many m h
  rw [x.sum_box,Finset.sum_add_distrib,← Finset.mul_sum] at b
  exact b.down (add_le_add le_rfl (x.tray_to_beam a d))

open scoped Classical in
lemma slide_price (g : T.Sound) (m : x.box ⊆ T.box) {d : ℝ} (h : |d| ≤ 1) :
    T.τ.p (T.base x.box + tap (x.beam a) d) ≤ d * wr a + we a :=
  (x.slide a g m h).cold (x.slide_good a g.toSafe m d)

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
