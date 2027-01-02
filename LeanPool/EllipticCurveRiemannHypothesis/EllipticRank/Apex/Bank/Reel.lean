/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Bank.Loud

/-! # Reels of old and shared voices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open Virtual Chip Filter Theater Sheet

variable {K P α : Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v : K →+* P}
variable {W : World S v α} {T : Theater S v α}

variable {N : Lens J}

open scoped Classical in
/-- Assignment of pieces to old inputs, symbols for those inputs, and
rows representing slot variables. -/
structure Reel (T : Theater S v α) (N : Lens J) (L : Desk C I G) where
  /-- The route of the lens `N` into the desk `L`. -/
  r : N.Route L
  /-- The symbols in `P` for each old input in `I` and each element of `α`. -/
  f : I → α → P
  /-- The row assigned to each slot, representing the slot variables. -/
  w : F.Slot → Row S P

open scoped Classical in
/-- The window of the span of the fine index `s`, given by the window of `N.x s.1`. -/
abbrev Lens.win (N : Lens J) (s : N.Fine) : C.Window (N.span s) := (N.x s.1).win _
open scoped Classical in
/-- The window of the pan of the zoom index `z`, given by the window of `N.z z.1`. -/
abbrev Lens.screen (N : Lens J) (z : N.Zoom) : C.Window (N.pan z) := (N.z z.1).win _

open scoped Classical in
/-- The type of relations on slots, `F.Entry → F.Slot → F.Slot → Prop`, of a fleet `F`. -/
abbrev Edges (F : Fleet) := F.Entry → F.Slot → F.Slot → Prop

namespace Reel
variable (D : Reel T N L)
variable (u : Log S P α)

open scoped Classical in
/-- The voice sending `u` to the value at `0` of `Sheet.old L D.f i` in the show at `u`. -/
def old (i : I) : T.Voice := fun u => (T.showAt u).value 0 (Sheet.old L D.f i)

open scoped Classical in
/-- Slot variable projected onto one of the pieces. -/
def tone (s : N.Fine) : T.Voice :=
  fun u => helm (T.showAt u) (N.span s) (T.sw D.w s.1 u)

open scoped Classical in
/-- Slot pieces assigned to i, summed. -/
def share (i : I) : T.Voice :=
  fun u => ∑ s ∈ over D.r.index i, D.tone s u

open scoped Classical in
/-- Old minus slot share (with explicit but redundant projection). -/
def diff (i : I) : T.Voice :=
  fun u => helm (T.showAt u) (L.U i) (D.old i u - D.share i u)

open scoped Classical in
/-- Slot quadratic expanded using pieces. -/
def trem (e : Edges F) (j : F.Entry) : T.Voice :=
  fun u => chord (fun s t : N.Fine => e j s.1 t.1) (fun s => D.tone s u)

open scoped Classical in
/-- On an output piece. -/
def note (e : Edges F) (z : N.Zoom) : T.Voice :=
  fun u => helm (T.showAt u) (N.pan z) (D.trem e z.1 u)

section
omit [Fintype I]

open scoped Classical in
lemma tone_fixed (s : N.Fine) :
    helm (T.showAt u) (N.span s) (D.tone s u) = D.tone s u :=
  ((T.showAt u).action 0).idempotent C (N.win s).cell _

open scoped Classical in
lemma old_shape (i) : D.old i u =
    helm (T.showAt u) (L.U i) ((T.showAt u).value 0 (.leaf (D.f i))) :=
  World.value_cut _ _ _ _

open scoped Classical in
lemma diff_shape (i) : D.diff i u = D.old i u - D.share i u := by
  unfold diff share
  rw [old_shape,map_sub,map_sum,helm,Action.idempotent _ _ (L.win i).cell]
  congr 1
  refine Finset.sum_congr rfl (fun s h => ?_)
  obtain rfl := mem_over.mp h
  rw [tone,helm,Action.inter _ _ (L.win _).cell (N.win s).cell,
    inter_eq_right.mpr (D.r.room s)]

end

open scoped Classical in
lemma pass_full : T.Passes (Full L D.f) u ↔ ∀ i, High L.d (D.old i u) := by
  simp [Passes,Full,full,body_iff,old_shape]

open scoped Classical in
lemma old_chord (j) :
    (T.showAt u).value 0 (song J L D.f j) =
      chord (edges J L j) (fun i => D.old i u) := by
  have z : (T.showAt u).value 0 (.leaf 0) = 0 := by simp [World.value,Room.eval]
  rw [song,read_total _ _ z (World.value_add _ _)]
  exact Finset.sum_congr rfl (fun _ _ => World.value_mul _ _ _ _)

open scoped Classical in
lemma pass_ask : T.Passes (Ask J L D.f) u ↔
    ∀ j, High (J.h j.1) (helm (T.showAt u) (J.Z j)
      (chord (edges J L j) (fun i => D.old i u))) := by
  simp [Passes,-Sigma.exists,Ask,ask,body_iff,old_chord]

open scoped Classical in
lemma trem_has (j) :
    D.trem J.has j u = chord (edges J L j) (fun i => D.share i u) :=
  (chord_pull D.r.index (fun i k => by dsimp [Stencil.has,edges]; rw [D.r.tag i,D.r.tag k])
    (fun _ => rfl)).symm

omit [Fintype I]

open scoped Classical in
lemma note_part (g : J.Good) (z : N.Zoom) :
    D.note Fleet.kept z u = D.note J.has z u -
      D.note (fun j s t => J.has j s t ∧ ¬Fleet.kept j s t) z u := by
  rw [eq_sub_iff_add_eq]
  unfold note trem
  rw [←map_add]
  exact congrArg _ (chord_part (fun _ _ => g.kept_has _ _ _) _)

open scoped Classical in
/-- Tune slot pieces high enough and output bounds are automatic.
Need only care about pairs hitting output piece: other terms vanish. -/
lemma high_note (e : Edges F) (z : N.Zoom) {a : N.Fine → ℝ} {b : ℝ}
    (x : ∀ s, High (a s) (D.tone s u))
    (g : ∀ s t, N.Hits z s t → e z.1 s.1 t.1 → b ≤ a s + a t) :
    High b (D.note e z u) := by
  rw [note,trem,chord,map_sum]
  refine .sum (fun ⟨s,t⟩ m => ?_)
  by_cases d : Disjoint (N.span s + N.span t) (N.pan z)
  · rw [helm,mul_miss_window _ (N.win s) (N.win t) (N.screen z).cell d
      (D.tone_fixed _ s) (D.tone_fixed _ t)]
    exact .zero
  · exact (((x s).mul (x t)).weaken (g s t d (mem_pairs.mp m))).cut (N.screen z).cell

open scoped Classical in
/-- Basic legality for the performance at u. -/
structure Sound : Prop where
  old (i) : High 0 (D.old i u)
  tone (s) : High 0 (D.tone s u)
  weave (s) : T.sw D.w s u = ∑ t, D.tone ⟨s,t⟩ u

open scoped Classical in
/-- Sound if old symbols integral and slots installed. -/
lemma sound {c : Cage J.D} (le : c.ignite D.w ≤ u.val) (unit : ∀ i k, ‖D.f i k‖ ≤ 1) :
    D.Sound u where
  old i := by
    rw [old_shape]
    apply High.cut _ (L.win i).cell
    rw [High,neg_zero,Real.exp_zero,World.value,Room.eval]
    exact World.norm_leaf _ _ _ 1 zero_le_one (unit i)
  tone s := (sw_high le _).cut (N.win s).cell
  weave s := (sw_cut le s).symm.trans ((N.x s).view ((T.showAt u).action 0) (T.sw D.w s u))

end Reel
end OAI.NumberTheory.EllipticRank.Apex
