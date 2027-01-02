/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Weave.Glass
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Weave.Stencil
public import LeanPool.EllipticCurveModularity.RankCircuits.Cash

/-! # Fine and zoom indices of a lens -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open scoped Classical in
/-- Subdivision of slot (`Fine`) and output (`Zoom`) windows. -/
structure Lens (J : Stencil C F G) where
  /-- The glass decomposition of each slot window `J.D s`. -/
  x : (s : F.Slot) → Glass (J.D s)
  /-- The glass decomposition of each output window `J.Z j`. -/
  z : (j : F.Entry) → Glass (J.Z j)

namespace Lens
variable (N : Lens J)

open scoped Classical in
/-- The sigma type of the index types `(N.x s).I` over the slots `s`. -/
abbrev Fine := (s : F.Slot) × (N.x s).I
open scoped Classical in
/-- The sigma type of the index types `(N.z j).I` over the entries `j`. -/
abbrev Zoom := (j : F.Entry) × (N.z j).I
open scoped Classical in
/-- The cell `(N.x f.1).cell f.2` of the fine index `f`. -/
abbrev span (f : N.Fine) := (N.x f.1).cell f.2
open scoped Classical in
/-- The cell `(N.z z.1).cell z.2` of the zoom index `z`. -/
abbrev pan (z : N.Zoom) := (N.z z.1).cell z.2

open scoped Classical in
/-- The predicate that the sum of the spans of `s` and `t` meets the pan of `z`. -/
def Hits (z : N.Zoom) (s t : N.Fine) :=
  ¬Disjoint (N.span s + N.span t) (N.pan z)

open scoped Classical in
/-- Addressing back to the old symbol windows. -/
structure Route (L : Desk C I G) where
  /-- The old symbol index assigned to each fine piece of the lens. -/
  index : N.Fine → I
  tag (s) : J.tag s.1 = L.tag (index s)
  room (s) : N.span s ⊆ L.U (index s)

open scoped Classical in
/-- Approximate degeneration scores, constant per piece and with off-term
gap d (less the error). -/
structure Focus (d δ : ℝ) where
  /-- The approximate degeneration score of each fine piece, at least `d`. -/
  a : N.Fine → ℝ
  /-- The approximate degeneration score of each zoom piece. -/
  b : N.Zoom → ℝ
  lo (s) : d ≤ a s
  equal : ∀ z s t, N.Hits z s t → Fleet.kept z.1 s.1 t.1 →
    |a s + a t - b z| ≤ δ
  high : ∀ z s t, N.Hits z s t → J.has z.1 s.1 t.1 → ¬Fleet.kept z.1 s.1 t.1 →
    b z + d - δ ≤ a s + a t

open scoped Classical in
omit [Fintype I] in
/-- Choose subdivisions, address slot pieces to old windows, sample scores. -/
lemma refine_score (good : J.Good) (fit : J.Fits L) {δ : ℝ} (dp : 0 < δ) :
    ∃ N : Lens J, Nonempty (N.Route L) ∧ Nonempty (N.Focus L.d δ) := by
  obtain ⟨S⟩ := good.scores
  let a s p := L.d * S.a s p
  let b j p := L.d * S.b j p
  choose x small cover using fun s => Glass.focus (J.slot s) (good.compact_slot s)
    (s := a s) (continuousOn_const.mul (S.cont_slot s)) (show 0 < δ/3 by positivity)
    (fun i : {i : I // J.tag s = L.tag i} => (L.win i.val).cell.isOpen) (fun p hp =>
      mem_iUnion.mpr (let ⟨i,h,e⟩ := fit.cover s p hp; ⟨⟨i,h⟩,e⟩))
  choose z fine _ using fun j => Glass.focus (J.out j) (good.compact_out j)
    (s := b j) (continuousOn_const.mul (S.cont_out j)) (show 0 < δ/3 by positivity)
    (fun _ : Unit => isOpen_univ) (fun _ _ => mem_iUnion.mpr ⟨(),trivial⟩)
  let N : Lens J := ⟨x,z⟩
  choose idx room using cover
  refine ⟨N,⟨⟨fun s => (idx s.1 s.2).val,fun s => (idx s.1 s.2).property,fun s => room s.1 s.2⟩⟩,?_⟩
  let m (s : N.Fine) := a s.1 ((x s.1).pt s.2)
  let n (j : N.Zoom) := b j.1 ((z j.1).pt j.2)
  obtain ⟨B,hB⟩ := (finite_range m).bddBelow
  have hit (j : N.Zoom) (s t : N.Fine) (h : N.Hits j s t) :
      ∃ p ∈ J.D s.1, ∃ r ∈ J.D t.1, p+r ∈ J.Z j.1 ∧
        |a s.1 p - m s| ≤ δ/3 ∧ |a t.1 r - m t| ≤ δ/3 ∧
        |b j.1 (p+r) - n j| ≤ δ/3 := by
    obtain ⟨_,⟨_,hp,_,hr,rfl⟩,hz⟩ := not_disjoint_iff.mp h
    exact ⟨_,(x s.1).sub s.2 hp,_,(x t.1).sub t.2 hr,
      (z j.1).sub j.2 hz,small _ _ _ hp,small _ _ _ hr,fine _ _ _ hz⟩
  refine ⟨⟨fun s => m s + (L.d-B),fun j => n j + 2*(L.d-B),
    fun s => by linarith only [show B ≤ m s from hB ⟨s,rfl⟩],?_,?_⟩⟩
  · intro j s t h kept
    obtain ⟨p,hp,r,hr,-,_,_,_⟩ := hit j s t h
    have : a s.1 p + a t.1 r = b j.1 (p+r) := by
      unfold a b
      rw [←mul_add,S.agree _ _ _ kept _ hp _ hr]
    cash -zeta
  · intro j s t h has off
    obtain ⟨p,hp,r,hr,hz,_,_,_⟩ := hit j s t h
    have : b j.1 (p+r) + L.d ≤ a s.1 p + a t.1 r := by
      simpa [a,b,mul_add] using mul_le_mul_of_nonneg_left
        (S.gap _ _ _ has off _ hp _ hr hz) fit.pos.le
    cash -zeta
end Lens
end OAI.NumberTheory.EllipticRank.Apex
