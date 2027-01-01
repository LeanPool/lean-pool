/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Draft
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Sides
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Reflect

/-! # Pairs of cuts -/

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

open Stage
namespace Cut

open scoped Classical in
/-- A physical deal from S at precise expansion T, on lot x. -/
structure Deal (C : D.Cut) (S T : D.Stage) {l : P.Lot} (x : D.Draw l) : Prop where
  draft : S.Draft T x
  first : C.take = x.box
  sound : C.Sound T

open scoped Classical in
/-- Pre and post stages of a deal modeling respective states. -/
structure Pair (C : D.Cut) (S V U : D.Stage) : Prop extends C.Feasible U where
  pre : S.Model U
  post : V.Model (C.post U)

variable {C : D.Cut} {S T U V : D.Stage} {l m : P.Lot} {x : D.Draw l}

namespace Pair

open scoped Classical in
lemma left (_r : C.Pair S V U) {a} (h : a ⊆ C.keep U) : a ⊆ U.box := h.trans (C.sub U)
open scoped Classical in
lemma right (_r : C.Pair S V U) {a} (h : a ⊆ C.keep U) : a ⊆ (C.post U).box := h.trans (C.save U)

open scoped Classical in
lemma cold (r : C.Pair S V U) (A : Cold P) (y : D.Draw A.slots)
    (a : y.box ⊆ C.keep U) : V.wallet.cold A ≤ S.wallet.cold A := by
  rw [r.pre.cold A y (r.left a),r.post.cold A y (r.right a)]
  exact r.replace r.pre.sound.toSafe a (r.pre.sound.block_good A (r.left a))
    (r.post.sound.block_good A (r.right a))

variable {K I : Shape P.g}

open scoped Classical in
lemma wire (r : C.Pair S V U) (b : Bundle P.W (K.prod I)) (i : Bundle P.W I)
    (y : D.Draw (b.prod i).slots) (a : y.box ⊆ C.keep U) :
    V.wallet.wire b i ≤ S.wallet.wire b i := by
  have f := (C.post U).fuel_fresh
  rw [r.post.wire b i y (r.right a) f, r.pre.wire b i y (r.left a)
    (f := (C.post U).fuel) (fun m => f (C.roots U m))]
  have R := r.pre.ready
  have ty := typed_right R (typed_left R (y.typed_beam (b.prod i) R r.pre.sound.toSafe (r.left a)))
  have l := y.live_beam (b.prod i) (r.left a)
  have u := y.live_beam (b.prod i) (r.right a)
  exact r.burn r.pre.sound.toSafe f
    (burn_live R ty (live_right l) (live_right (live_left l)))
    (burn_live R ty (live_right u) (live_right (live_left u)))

end Pair
namespace Deal

open scoped Classical in
lemma ready (d : C.Deal S T x) : D.Ready := d.draft.ready
open scoped Classical in
lemma pre (d : C.Deal S T x) : T.Safe := d.draft.sound.toSafe
open scoped Classical in
lemma feasible (d : C.Deal S T x) : C.Feasible T := d.sound.toFeasible

open scoped Classical in
lemma state (d : C.Deal S T x) : (C.post T).State where
  toSound := d.sound.post_sound d.ready d.draft.sound
  stored z p := by
    rcases Finset.mem_union.mp p with a | b
    · rw [keep,d.first] at a
      exact d.draft.state.stored z (d.draft.clean a)
    exact d.sound.owned z b

open scoped Classical in
lemma pair (d : C.Deal S T x) (o : C.Side T U) : C.Pair S (C.post T) U :=
  ⟨o.feasible d.feasible, d.draft.more o.opens,
    d.ready, d.state, o.post d.ready d.feasible d.pre⟩

open scoped Classical in
lemma side (d : C.Deal S T x) (h : S.wallet.Has (l.prod m)) :
    ∃ U, ∃ y : D.Draw m, C.Side T U ∧ y.box ⊆ C.keep U := by
  have k : Enough (C.keep T) m := by
    rw [keep,d.first]
    exact (d.draft.opens.enough.mpr h).after x d.draft.sub
  obtain ⟨a,y,s,u⟩ := k.draw (C.post T).τ.roots
  exact ⟨T.plus a,y,⟨a,s,rfl⟩,by rwa [d.feasible.keep_more d.pre s]⟩

open scoped Classical in
lemma spent (d : C.Deal S T x) :
    (C.post T).wallet.spent ≤ S.wallet.spent + l.bill - C.rebate T := by
  change D.spent _ ≤ _
  rw [d.feasible.spent]
  exact sub_le_sub d.draft.spent le_rfl

open scoped Classical in
lemma mint (d : C.Deal S T x) (t : P.Port) (hero : Bool) (n : ℕ) (pos : 0 < n)
    (src : t.stamp.source = none) (h : t.stamp.hero = hero)
    (s : n ≤ stock C.give (.key t)) :
    S.wallet.Mint (C.post T).wallet t hero n where
  source := src
  hero := h
  copies := s.trans (stock_mono (C.mint T) _)
  fresh := by
    have p := stock_zero.not.mp (pos.trans_le s).ne'
    push Not at p
    obtain ⟨z,j,e⟩ := p
    exact stock_zero.mpr fun _ a b => d.feasible.sep _ (d.draft.opens.sub a) _ j (b.trans e.symm)

open scoped Classical in
lemma receipt (d : C.Deal S T x) : Receipt S.wallet l (C.post T).wallet where
  shelf k := by
    refine (stock_mono d.draft.opens.sub (.key k)).trans ?_
    rw [← stock_sdiff d.feasible.take,show stock C.take (.key k) = needs l k by
      rw [d.first,x.stock_box,wanted_key]]
    exact Nat.add_le_add_right (stock_mono (C.save T) _) _
  papers := d.draft.papers
  ink := d.draft.papers.trans (add_le_add le_rfl (blanks_le l))
  spent := d.spent.trans (sub_le_self _ (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (P.wt_nn _) ((d.feasible.good d.pre).gain_nonneg _)))
  cold A h := by
    obtain ⟨_,_,o,a⟩ := d.side h
    exact (d.pair o).cold A _ a
  wire b i h := by
    rw [← Bundle.slots_prod] at h
    obtain ⟨_,y,o,a⟩ := d.side h
    exact (d.pair o).wire b i y a

end Deal
end Cut
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
