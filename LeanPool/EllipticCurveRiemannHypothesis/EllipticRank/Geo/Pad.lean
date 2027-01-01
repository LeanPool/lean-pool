/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Tactic.DeriveFintype
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Routes
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Drum
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Limits

/-! # Events keyed by layer and node -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise

variable {p : Stage}

open scoped Classical in
/-- Stage slots at selected nodes. -/
def Seat (X : Mask p) (x : Slot p) := x.house = false ∧ X x.node

open scoped Classical in
/-- Packed pattern between seats of matching shares; not using cable fuels. -/
structure Parade (p : Stage) where
  /-- The first mask of the parade, whose seats contain the `xs` of the piece. -/
  X : Mask p
  /-- The second mask, whose share count is close to that of `X`. -/
  Z : Mask p
  balanced : Close (p.e.s^10) (shareCount X) (shareCount Z)
  /-- The packed piece of `p.stock` joining the seats of `X` and `Z`. -/
  star : Piece p.stock
  packed : star.Packed p.e
  xs (x : Slot p) : x ∈ star.xs ↔ Seat X x
  zs (x : Slot p) : x ∈ star.zs → Seat Z x
  dark (y : Cable p) : Sum.inl y ∉ star.ys

namespace Parade
variable (r : Parade p)

open scoped Classical in
/-- Finiteness of the type of nodes at stage `p`, obtained from `Fintype.ofFinite`. -/
local instance fintypeNode (p : Stage) : Fintype (Node p) := Fintype.ofFinite _

open scoped Classical in
/-- Finiteness of the type of layers at stage `p`, obtained from `Fintype.ofFinite`. -/
local instance fintypeLayer (p : Stage) : Fintype (Layer p) := Fintype.ofFinite _

/-- Keys of events: a star, a down or up key at a layer and node, or an over key at a layer. -/
inductive Key (p : Stage)
| star
| down (j : Layer p) (u : Node p)
| up (j : Layer p) (u : Node p)
| over (j : Layer p)
deriving Fintype

open scoped Classical in
/-- The condition under which the event with a given key is included. -/
def Good : Key p → Prop
| .star => True
| .down _ u => ¬ r.Z u
| .up j u => j.Open ∧ ¬ r.X u
| .over j => j.Open

open scoped Classical in
/-- Piece in the padded parade. Besides given star piece: cable
hub to stage outside Z, stage to next hub outside X, hub of Z to next hub
of X (no outgoing cables toward a next layer from top). -/
def event : (k : Key p) → r.Good k → Piece p.stock
| .star, _ => r.star
| .down j u, _ => (j.attic (· = u)).line (j.hall u) 1
| .up j u, g => (j.hall u).line ((j.next g.1).attic (· = u)) 1
| .over j, h => (j.attic r.Z).line ((j.next h).attic r.X) Hue.red.tag

open scoped Classical in
theorem event_pack (k h) : (r.event k h).Packed p.e := by
  cases k with
  | star => exact r.packed
  | down j u => exact (j.descend u).packed
  | up j u => exact (j.ascend h.1 u).packed
  | over j => exact (j.forward h _ _ r.balanced).packed

open scoped Classical in
/-- The event key of a slot, determined by whether it is a house slot and by the tests `X` and `Z`.
-/
def xKey (x : Slot p) : Key p :=
  if x.house then
    if r.Z x.node then .over x.layer else .down x.layer x.node
  else if r.X x.node then .star else .up x.layer x.node

open scoped Classical in
private def prev (j : Layer p) : Layer p := ⟨j.val-1,by have := j.isLt; omega⟩

open scoped Classical in
@[simp] private theorem prev_next (j : Layer p) (h) : prev (j.next h) = j :=
  Fin.ext (Nat.add_sub_cancel ..)

/- z decode. -/
open scoped Classical in
private def zKey (x : Slot p) : Key p :=
  if x.house then
    if r.X x.node then .over (prev x.layer) else .up (prev x.layer) x.node
  else if r.Z x.node then .star else .down x.layer x.node

open scoped Classical in
private def yKey : Label p → Key p := Sum.elim (fun y => r.xKey y.1) (fun _ => .star)

open scoped Classical in
theorem x_decode {k h} {x : Slot p} (hx : x ∈ (r.event k h).xs) : r.xKey x = k := by
  cases k with
  | star =>
    obtain ⟨e,g⟩ := (r.xs x).mp hx
    simp [xKey,e,g]
  | down j u =>
    change x ∈ j.roof (· = u) at hx
    change ¬ r.Z u at h
    simp [xKey,hx.1,hx.2.1,hx.2.2,h]
  | up j u =>
    change x ∈ j.ground u at hx
    simp [xKey,hx.1,hx.2.1,hx.2.2,h.2]
  | over j =>
    change x ∈ j.roof r.Z at hx
    simp [xKey,hx.1,hx.2.1,hx.2.2]

open scoped Classical in
private theorem z_decode {k h} {z : Slot p} (hz : z ∈ (r.event k h).zs) : r.zKey z = k := by
  cases k with
  | star =>
    obtain ⟨e,g⟩ := r.zs z hz
    simp [zKey,e,g]
  | down j u =>
    change z ∈ j.ground u at hz
    change ¬ r.Z u at h
    simp [zKey,hz.1,hz.2.1,hz.2.2,h]
  | up j u =>
    change z ∈ (j.next h.1).roof (· = u) at hz
    simp [zKey,hz.1,hz.2.1,hz.2.2,h.2]
  | over j =>
    change z ∈ (j.next h).roof r.X at hz
    simp only [zKey, hz.2.1, ↓reduceIte, hz.2.2, hz.1, Key.over.injEq]
    exact prev_next j h

open scoped Classical in
private theorem y_decode {k h} {y : Label p} (hy : y ∈ (r.event k h).ys) : r.yKey y = k := by
  cases k with
  | star =>
    cases y with
    | inl b => exact (r.dark b hy).elim
    | inr => rfl
  | _ =>
    rcases hy with ⟨x,hx,z,-,rfl⟩
    exact r.x_decode (h := h) (x := x) hx

open scoped Classical in
/-- The union of the event pieces over all good keys. -/
def out := Piece.union (fun k : {k // r.Good k} => r.event k.val k.property)

open scoped Classical in
private theorem out_pack : r.out.Packed p.e :=
  Piece.Packed.union (fun k => r.event_pack k.val k.property) {
    x := fun h g => Subtype.ext ((r.x_decode h).symm.trans (r.x_decode g))
    y := fun h g => Subtype.ext ((r.y_decode h).symm.trans (r.y_decode g))
    z := fun h g => Subtype.ext ((r.z_decode h).symm.trans (r.z_decode g))
  }

open scoped Classical in
/-- Full activation criterion holds for padded gate. -/
theorem ready : Ready p.e p.stock p.L⁻¹ r.out.table := by
  refine Slot.bridge_ready r.out_pack (fun x h => Set.mem_iUnion.mpr ?_)
  cases e : x.house with
  | false =>
    by_cases g : r.X x.node
    · exact ⟨⟨.star,trivial⟩,(r.xs x).mpr ⟨e,g⟩⟩
    · exact ⟨⟨.up x.layer x.node,h,g⟩,rfl,e,rfl⟩
  | true =>
    by_cases g : r.Z x.node
    · exact ⟨⟨.over x.layer,h⟩,rfl,e,g⟩
    · exact ⟨⟨.down x.layer x.node,g⟩,rfl,e,rfl⟩

open scoped Classical in
theorem seat_edge {x y z} (hx : Seat r.X x) :
    r.out.edge x y z ↔ r.star.edge x y z := by
  constructor
  · rintro ⟨⟨k,h⟩,e⟩
    have t := r.x_decode ((r.event_pack k h).good.x e)
    have s : r.xKey x = .star := by simp [xKey,hx.1,hx.2]
    have : k = .star := t.symm.trans s
    clear t
    subst k
    exact e
  · exact fun e => ⟨⟨.star,trivial⟩,e⟩

open scoped Classical in
/-- Restriction to star inputs recovers given pattern there. -/
theorem seat_table {x y z} (hx : Seat r.X x) :
    r.out.table z x y = r.star.table z x y := by
  simp [Piece.table,r.seat_edge hx]

end Parade
end OAI.NumberTheory.EllipticRank.Geo
