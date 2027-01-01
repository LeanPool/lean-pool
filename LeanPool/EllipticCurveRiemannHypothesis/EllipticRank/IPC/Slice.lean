/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Play

/-! # Slices and boxes of family draws -/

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

namespace Draw

variable {I J : Type} [Fintype I] [Fintype J] {l : P.Lot} (x : D.Draw (.pi fun _ : I => l))

open scoped Classical in
/-- The union of the boxes of the components indexed by `s`. -/
def boxes (s : Finset I) : D.Box := s.biUnion fun i => (x.nth i).box

open scoped Classical in
lemma all_boxes : x.boxes Finset.univ = x.box := by
  ext
  simp only [boxes, Finset.mem_biUnion, mem_iff, Finset.mem_univ, true_and]
  symm; exact Sigma.exists

open scoped Classical in
lemma tray_boxes (s : Finset I) :
    tray (x.boxes s) = ∑ i ∈ s, tray (x.nth i).box :=
  Finset.sum_biUnion (fun _ _ _ _ n => x.nth_dis n)

open scoped Classical in
lemma boxes_sub (s : Finset I) : x.boxes s ⊆ x.box :=
  Finset.biUnion_subset.mpr fun _ _ => x.nth_sub _

open scoped Classical in
lemma boxes_dis {s : Finset I} {i} (n : i ∉ s) : Disjoint (x.boxes s) (x.nth i).box :=
  Finset.disjoint_left.mpr fun _ m => by
    obtain ⟨j,h,k⟩ := Finset.mem_biUnion.mp m
    exact Finset.disjoint_left.mp (x.nth_dis (by rintro rfl; contradiction)) k

open scoped Classical in
lemma boxes_insert [DecidableEq I] (s : Finset I) (i) :
    x.boxes (insert i s) = (x.nth i).box ∪ x.boxes s := by simp [boxes]

open scoped Classical in
/-- The draw on the sub-family indexed through the embedding `f`. -/
def slice (f : J ↪ I) : D.Draw (.pi fun _ : J => l) :=
  x.pick (fun p => ⟨f p.1,p.2⟩)
    (by
      rintro ⟨i,a⟩ ⟨j,b⟩ h
      obtain ⟨u,v⟩ := Sigma.mk.inj h
      cases f.injective u; cases eq_of_heq v; rfl)
    (fun _ => rfl)

open scoped Classical in
lemma slice_nth (f : J ↪ I) (j) : (x.slice f).nth j = x.nth (f j) := rfl

open scoped Classical in
lemma slice_box (f : J ↪ I) :
    (x.slice f).box = x.boxes (Finset.univ.map f) := by
  rw [← all_boxes]
  ext; simp [boxes,slice_nth]

open scoped Classical in
lemma perm_box (f : Equiv.Perm I) :
    (x.slice f.toEmbedding).box = x.box := by
  simp [slice_box,all_boxes]

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
