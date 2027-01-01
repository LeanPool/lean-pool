/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.IPC.Stage

/-! # Tags, tickets and boxes -/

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

variable {s : P.W.Slot} {a b : D.Box} {x : D.Ticket} {s₀ : P.C.Slot}

open scoped Classical in
@[simp] lemma slot_ticket (x : D.Tag s) : x.ticket.slot = s := rfl

open scoped Classical in
lemma Tag.ticket_injective : Function.Injective (ticket (D := D) (s := s)) :=
  fun _ _ h => eq_of_heq (Ticket.mk.inj h).2

open scoped Classical in
lemma Ticket.by_slot (x : D.Ticket) (e : x.slot = s) :
    ∃ y : D.Tag s, x = y.ticket := by cases e; exact ⟨_,rfl⟩

open scoped Classical in
lemma Tag.cast_ticket {s t : P.W.Slot} (e : s = t) (x : D.Tag s) :
    (e ▸ x : D.Tag t).ticket = x.ticket := by cases e; rfl

open scoped Classical in
lemma supplier_inj : Function.Injective P.supplier := by
  intro _ _ e; exact Option.some.inj (congrArg (·.stamp.source) e)

open scoped Classical in
lemma supply_inj : Function.Injective P.supply.slot := by
  rintro (k|_) (k'|_) e
  · exact congrArg _ (supplier_inj (Catalog.Slot.key.inj e))
  · cases e
  · cases e
  · cases e; rfl

open scoped Classical in
lemma not_owned_iff : ¬ owned s ↔ ∃ u, s = P.supply.slot u := by
  constructor
  · cases s with
    | aux a => exact fun _ => ⟨.aux a,rfl⟩
    | key t =>
      intro h
      obtain ⟨k,rfl⟩ := not_not.mp (show ¬¬t.Native from h)
      exact ⟨.key k,rfl⟩
  · rintro ⟨k|_,rfl⟩
    · exact fun h => h ⟨_,rfl⟩
    · exact id

open scoped Classical in
lemma Ticket.Fresh.free (h : x.Fresh) : ¬ owned x.slot := by
  obtain ⟨_,_,rfl⟩ := h
  exact not_owned_iff.mpr ⟨_,rfl⟩

open scoped Classical in
lemma Ticket.Fresh.origin {x : D.Tag (P.supply.slot s₀)} (h : x.ticket.Fresh) :
    ∃ z, x = D.buy s₀ z := by
  obtain ⟨_,z,e⟩ := h
  cases supply_inj (P := P) (congrArg Ticket.slot e)
  exact ⟨z,Tag.ticket_injective e⟩

open scoped Classical in
lemma Ticket.Fresh.typed (R : D.Ready) (h : x.Fresh) : typed x.tag := by
  obtain ⟨k|_,z,rfl⟩ := h
  · exact R.issue_typed k z
  · trivial

open scoped Classical in
lemma wrate_supply (s) : wrate (P.supply.slot s) = P.rate s := by cases s <;> rfl

open scoped Classical in
lemma werr_supply (s) : werr (P.supply.slot s) = P.s.dust := by cases s <;> rfl

open scoped Classical in
lemma toll_supply (s) : toll (P.supply.slot s) = P.cost s := by cases s <;> rfl

open scoped Classical in
lemma tray_mono (h : a ⊆ b) (d) : tray a d ≤ tray b d := by
  rw [← Finset.union_sdiff_of_subset h]
  unfold tray; rw [Finset.sum_union Finset.disjoint_sdiff]
  exact Test.fst_le

open scoped Classical in
@[simp] lemma tray_empty (d) : tray (∅ : D.Box) d = 0 := by simp [tray]

open scoped Classical in
@[simp] lemma tray_singleton (x : D.Ticket) (d) : tray {x} d = tap x.sig d := by simp [tray]

open scoped Classical in
lemma tray_union (h : Disjoint a b) (d) :
    tray (a ∪ b) d = tray a d + tray b d := Finset.sum_union h

open scoped Classical in
lemma in_tray (h : x ∈ a) (d) : tap x.sig d ≤ tray a d := by
  simpa using tray_mono (Finset.singleton_subset_iff.mpr h) d

open scoped Classical in
@[simp] lemma tray_stamp (a : D.Box) (d u) : (tray a d).stamp u = tray a u := by simp [tray]

open scoped Classical in
@[simp] lemma tray_dil (a : D.Box) (d u) : (tray a d).dil u = tray a (u*d) := by simp [tray]

open scoped Classical in
lemma sites_mono (h : a ⊆ b) : sites a ⊆ sites b := Finset.image_subset_image h

open scoped Classical in
lemma site (h : x ∈ a) : x.loc ∈ sites a := Finset.mem_image_of_mem _ h

open scoped Classical in
lemma box_dis (h : Disjoint (sites a) (sites b)) : Disjoint a b :=
  Finset.disjoint_left.mpr (fun _ l r => Finset.disjoint_left.mp h (site l) (site r))

open scoped Classical in
@[simp] lemma sites_empty : sites (∅ : D.Box) = ∅ := by simp [sites]

open scoped Classical in
@[simp] lemma sites_singleton (x : D.Ticket) : sites {x} = {x.loc} := by simp [sites]

open scoped Classical in
@[simp] lemma sites_union (a b : D.Box) : sites (a ∪ b) = sites a ∪ sites b := Finset.image_union ..

namespace Supply

variable {r t : Finset E.Root}

open scoped Classical in
lemma empty : Supply r (∅ : D.Box) := by constructor <;> simp

open scoped Classical in
lemma single (h : x.Fresh) (m : x.loc ∉ r) : Supply r {x} := by constructor <;> simp [h,m]

open scoped Classical in
lemma sub (g : Supply r b) (h : a ⊆ b) : Supply r a :=
  ⟨fun _ m => g.fresh _ (h m),g.inj.mono h,g.dis.mono_right (sites_mono h)⟩

open scoped Classical in
lemma at_roots (g : Supply r a) (h : Disjoint t (sites a)) : Supply t a :=
  ⟨g.fresh,g.inj,h⟩

open scoped Classical in
lemma mono (g : Supply t a) (h : r ⊆ t) : Supply r a :=
  g.at_roots (g.dis.mono_left h)

open scoped Classical in
lemma union (g : Supply r a) (h : Supply r b) (d : Disjoint (sites a) (sites b)) :
    Supply r (a ∪ b) where
  fresh _ m := (Finset.mem_union.mp m).elim (g.fresh _) (h.fresh _)
  dis := by simp [g.dis,h.dis]
  inj := by
    rw [Finset.coe_union]
    rintro x (m|m) y (n|n) e
    · exact g.inj m n e
    · exact (Finset.disjoint_left.mp d (site m) (e.symm ▸ site n)).elim
    · exact (Finset.disjoint_right.mp d (site m) (e.symm ▸ site n)).elim
    · exact h.inj m n e

open scoped Classical in
lemma sdiff (g : Supply r b) (h : a ⊆ b) : Disjoint (sites a) (sites (b \ a)) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,n,e⟩ := Finset.mem_image.mp hz'
  obtain ⟨iy,ny⟩ := Finset.mem_sdiff.mp n
  exact ny ((g.inj iy (h m) e).symm ▸ m)

open scoped Classical in
lemma card (g : Supply r a) : (sites a).card = a.card := Finset.card_image_iff.mpr g.inj

end Supply
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
