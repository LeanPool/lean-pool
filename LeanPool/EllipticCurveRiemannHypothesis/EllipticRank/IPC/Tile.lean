/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Press

/-! # Films and tiles -/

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

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

variable (A : D.Press a img n) (i : Fin n)

open scoped Classical in
lemma film_eq :
    A.film i = tray (A.x.nth i).box (if img then -1 else 0) +
      tap (right (A.src i)) (if img then 0 else 1) := by
  rw [film,Draw.film_cold]
  congr 1
  · exact (A.x.nth i).starts_const _

open scoped Classical in
lemma tile_le (d : ℝ) :
    A.tile i d ≤ tap (A.src i) (if img then -1 else d) +
      tap (right (A.src i)) (if img then d else 1) := by
  cases img
  · exact Test.both Test.snd_le (tap_left Test.fst_le)
  · exact le_rfl

open scoped Classical in
lemma read : A.tile i ≤ A.film i := by
  rw [film_eq]
  exact (A.tile_le i 0).trans (add_le_add ((A.x.nth i).tray_to_beam a _) le_rfl)

open scoped Classical in
lemma write : A.film i ≤ A.tile i := by
  rw [film_eq]
  refine le_trans (add_le_add ((A.x.nth i).beam_to_tray a _) le_rfl) ?_
  cases img
  · exact Test.both
        (tap_zip Test.snd_le ((Test.exact_mono (by norm_num : (0:ℝ) ≤ 1)).trans Test.fst_le))
      Test.fst_le
  · exact le_rfl

open scoped Classical in
lemma tile_stamp (d : ℝ) : (A.tile i d).stamp 0 ≤ tray (A.x.nth i).box := by
  have e : (A.tile i d).stamp 0 = (A.tile i).stamp 0 := by simp [tile]
  rw [e]
  exact (Test.stamp_mono 0 (A.read i)).trans (Draw.film_stamp_le ..)

open scoped Classical in
lemma tray_le : tray (A.x.nth i).box ≤ (A.tile i).stamp 0 := by
  refine le_trans ?_ (Test.stamp_mono 0 (A.write i))
  rw [film_eq,Test.add_stamp,tray_stamp]; exact Test.fst_le

namespace Fit

variable {A} {T : D.Stage} (h : A.Fit T)
include h

open scoped Classical in
lemma R : D.Ready := h.model.ready
open scoped Classical in
lemma g : T.Sound := h.model.sound

open scoped Classical in
lemma ith (j) : (A.x.nth j).box ⊆ T.box := (A.x.nth_sub _).trans h.sub
open scoped Classical in
lemma type_src (j) : D.machine.Typed _ (A.src j) :=
  (A.x.nth j).typed_beam a h.R h.g.toSafe (h.ith j)
open scoped Classical in
lemma type_out (j) : D.machine.Typed _ (A.out j) := by
  cases img
  · exact typed_left h.R (h.type_src j)
  · exact typed_right h.R (h.type_src j)

open scoped Classical in
lemma feasible : A.cut.Feasible T where
  take := h.sub
  sep y m _ q := by
    obtain ⟨_,rfl⟩ := A.mem_iff.mp q; exact h.fresh y m
  owned _ q := by
    obtain ⟨_,rfl⟩ := A.mem_iff.mp q; exact Port.not_native_of_source (t := A.port) rfl
  typed _ q := by
    obtain ⟨_,rfl⟩ := A.mem_iff.mp q; exact h.type_out _
  sites := by
    rw [foyer]; intro r m
    obtain ⟨_,q,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨_,rfl⟩ := A.mem_iff.mp q
    exact h.g.y
  dis := by simp [cut]
  ht := by simp [cut]
  out := by
    rw [freeze_tray]
    apply Knows.blind
    simp only [cut,rootsTest_empty,add_zero,Test.sum_stamp,tray_stamp]
    rw [← A.x.all_boxes,A.x.tray_boxes]
    exact Finset.sum_le_sum fun _ _ => A.tile_stamp _ _
  recover := by
    rw [freeze_tray]
    apply Knows.blind
    simp only [cut,rootsTest_empty,add_zero,Test.sum_stamp,tray_stamp]
    rw [← A.x.all_boxes,A.x.tray_boxes]
    exact Finset.sum_le_sum fun _ _ => A.tray_le _

open scoped Classical in
lemma safe : (A.post T).Safe := h.feasible.safe h.g.toSafe
open scoped Classical in
lemma ready : T.τ.Ready A.cut.freeze (A.cut.hold T) := by
  rw [← A.foyer T]
  exact h.feasible.ready h.g.toSafe

open scoped Classical in
lemma charge : T.τ.charge A.cut.freeze (A.cut.hold T) = A.full := by
  have p := A.x.panel_model (blueprint a img) h.model h.sub Finset.univ n (by simp)
  rw [Trace.charge,Cut.order_eq,full,← p.2]
  have g := h.ready.order
  rw [Cut.order_eq] at g
  apply le_antisymm
  · refine (p.1.bid.down ?_).cold g
    rw [tape,Draw.panel,A.x.all_boxes]
    exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => A.read _)
  · refine (g.bid.down ?_).cold p.1
    rw [tape,Draw.panel,A.x.all_boxes]
    exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => A.write _)

open scoped Classical in
lemma rest_good (j) : T.τ.Good (A.rest j T) :=
  (A.x.panel_model (blueprint a img) h.model h.sub (Finset.univ.erase j) _ rfl).1

open scoped Classical in
lemma rest_price (j) : T.τ.p (A.rest j T) ≤ A.full - A.score + A.loss :=
  A.x.panel_erase (blueprint a img) h.model h.sub h.hn (by simp) j

open scoped Classical in
lemma refit {U} (m : A.market.Model U) (k : A.cut.Feasible U) : A.Fit U where
  model := m
  sub := k.take
  fresh y a := k.sep y a _ (A.mem ⟨0, by have := h.hn; omega⟩)
  nh := h.nh
  size := h.size
  hn := h.hn

end Fit
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
