/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.ProbeCalculus.SaturationWorld
public import LeanPool.BealConjecture.ProbeCalculus.Attachment

/-! # Saturation Diamond in the Probe Calculus development -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace Saturation

variable {c d e : Chart L}

open scoped Classical in
/-- The symm of type `Iso d c where e i` used in the probe model. -/
def Iso.symm (h : Iso c d) : Iso d c where
  e i := (h.e i).symm
  ctx := h.ctx.symm
  map i ω := (h.e i).symm_apply_eq.mpr (h.map i ω).symm
  supp := h.supp.symm

open scoped Classical in
/-- Edge following an isomorphism. -/
def Edge.transport (f : Edge c) (h : Iso c d) : Edge d where
  tag := f.tag
  x i t := f.x i (h.e i t)
  supplies := f.supplies.ext h.ctx.ext
  addr := f.addr
  fresh := h.supp ▸ f.fresh
  request := by simpa only [h.map] using f.request

open scoped Classical in
/-- Transport a saturation edge across a chart isomorphism. -/
def Edge.isoTransport (f : Edge c) (h : Iso c d) :
    Iso f.target (f.transport h).target where
  e i := (h.e i).prodCongr (Equiv.refl _)
  ctx := h.ctx.att _ _
  map i ω := Prod.ext (h.map i ω) rfl
  supp := congrArg (insert f.addr) h.supp

open scoped Classical in
/-- Edge following a distinct edge. -/
def Edge.after (f g : Edge c) (h : f.addr ≠ g.addr) : Edge g.target where
  tag := f.tag
  x i p := f.x i p.1
  supplies := f.supplies.ext (c.ctx.att_ext ..)
  addr := f.addr
  fresh := fun m => f.fresh ((Finset.mem_insert.mp m).resolve_left h)
  request := f.request

open scoped Classical in
/-- The swap for the probe model, given by `swap3 .. ctx := c.ctx.att_swap .. map _ _ := rfl
  supp := Finset.insert_comm ..`. -/
def Edge.swap (f g : Edge c) (h : f.addr ≠ g.addr) :
    Iso (g.after f (Ne.symm h)).target (f.after g h).target where
  e _ := swap3 ..
  ctx := c.ctx.att_swap ..
  map _ _ := rfl
  supp := Finset.insert_comm ..

open scoped Classical in
/-- Amalgamation: the free-attachment preorder is confluent. -/
theorem diamond (hd : c ≤ d) (he : c ≤ e) : ∃ k, d ≤ k ∧ e ≤ k := by
  refine Relation.church_rosser (r := Step) ?_ hd he
  rintro c d e hd (h | g)
  · exact ⟨d, .refl, .tail (.single (.iso h.symm)) hd⟩
  rcases hd with h | f
  · exact ⟨_, .single (.edge (g.transport h)), .single (.iso (g.isoTransport h))⟩
  by_cases h : f.addr = g.addr
  · obtain rfl := Edge.addr_injective h
    exact ⟨_, .refl, .refl⟩
  · exact ⟨_, .single (.edge (g.after f (Ne.symm h))),
        .tail (.single (.edge (f.after g h))) (.iso (g.swap f (Ne.symm h)))⟩

open scoped Classical in
instance (c : Chart L) : IsDirectedOrder (Set.Ici c) := by
  constructor
  rintro ⟨_,hd⟩ ⟨_,he⟩
  obtain ⟨k,hdk,hek⟩ := diamond hd he
  exact ⟨⟨k,le_trans hd hdk⟩, hdk, hek⟩

end Saturation

namespace World

open scoped Classical in
instance (W : World L) : W.charts.NeBot := by unfold charts; infer_instance

open scoped Classical in
theorem eventually_ge {c : Chart L} (hc : W.root ≤ c) : ∀ᶠ d in W.charts, c ≤ d :=
  eventually_ge_atTop (⟨c,hc⟩ : Set.Ici W.root)

open scoped Classical in
theorem eventually_root_le (W : World L) : ∀ᶠ c in W.charts, W.root ≤ c :=
  eventually_ge le_rfl

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
