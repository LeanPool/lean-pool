/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Firing
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Index

/-! # Racks of bed assignments -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

open FiniteEnum

section Extend
variable {α β : Type*} {γ : β → Type*} [∀ i, Zero (γ i)]
variable (j : α ↪ β) (f : ∀ i, γ (j i))

open scoped Classical in
/-- The function equal to `f i` at `j i` and zero off the range of `j`. -/
def scatter (b : β) : γ b :=
  if h : b ∈ Set.range j then h.choose_spec ▸ f h.choose else 0

open scoped Classical in
@[simp] theorem scatter_range (i) : scatter j f (j i) = f i := by
  have h : j i ∈ Set.range j := ⟨_,rfl⟩
  simp only [scatter, h, ↓reduceDIte]
  have (a) (e : j a = j i) : (e ▸ f a : γ (j i)) = f i := by
    cases j.injective e; rfl
  exact this _ _

open scoped Classical in
theorem scatter_off (b) (h : b ∉ Set.range j) : scatter j f b = 0 := by simp [scatter,h]

end Extend

section Finite
variable {F : Frame} (v : V F) (s : Finset (letters F).Key)

open scoped Classical in
/-- The family `i ↦ temper v (emb s i)` of beds. -/
abbrev tray := fun i => temper v (emb s i)
open scoped Classical in
/-- The product slab of the trays indexed by `s`. -/
abbrev stockroom := letI := Fintype.ofFinite (Seq s); Slab.pi (tray v s)

open scoped Classical in
/-- The assignment on the stockroom giving each key of `s` its coordinate and zero elsewhere. -/
def racked : Assign (stockroom v s) :=
  scatter (emb s) fun i =>
    Pi.evalAddMonoidHom (fun k => (tray v s k).A) i

open scoped Classical in
@[simp] theorem racked_at (i) :
    racked v s (emb s i) = Pi.evalAddMonoidHom _ i :=
  scatter_range _ _ _

open scoped Classical in
theorem racked_off {j} (h : j ∉ s) : racked v s j = 0 :=
  scatter_off _ _ _ (by rintro ⟨i,rfl⟩; exact h (emb_mem ..))

end Finite

variable {z : Input} {ω : Oracle.Eye} {x y u : Bed z}

open scoped Classical in
/-- The links `f` and `g` have equal targets and heterogeneously equal values. -/
@[internal] def SameLink (f : Link x y) (g : Link x u) :=
  ★(y = u ∧ HEq f g)

open scoped Classical in
theorem same_sink {f : Link x y} {g : Link x u} (e : SameLink f g) :
    f.Sink ω ↔ g.Sink ω := by
  obtain rfl : y = u := by standardize with e; exact e.1
  rw [show f = g from by standardize with e; exact eq_of_heq e.2]

variable (ω) (v : Mode z) (s : HFinset (keys (abc z)))

open scoped Classical in
/-- The internal map from indices of `s` to beds given by `tray v s`. -/
@[internal] def shelf : idx s ⟶ᵢ beds z := ★(tray v s)
open scoped Classical in
/-- The product bed of the shelf of `s`. -/
@[internal] def room := Bed.pi (shelf v s)

open scoped Classical in
/-- Reference assignment (variables on set interpreted by themselves). -/
@[internal] def rack : Firing (room v s) := ★(racked v s)

open scoped Classical in
theorem shelf_val (i : idx s) :
    shelf v s i = fuel v (atIdx s i) := by standardize; rfl

open scoped Classical in
/-- Freeness from componentwise sink rule. -/
theorem free_rack (h : (stock z).Fits s) : (rack v s).Free ω v s := by
  have := h.1
  have t (i) : Bed.Mirror ω (shelf v s i) := by
    rw [shelf_val]; exact mirror_fuel ω v (h.2 _ (mem ..))
  have m : (room v s).Mirror ω := .pi t
  refine ⟨m,⟨m.ready,?_⟩,?_⟩
  · intro j hj
    by_cases p : j ∈ s
    · obtain ⟨i,rfl⟩ := cover s p
      refine (same_sink ?_).mpr ((t i).face m.ready (Link.face_proj _ i))
      standardize; exact ⟨rfl,heq_of_eq (racked_at ..)⟩
    · rw [show (rack v s).send v j = 0 from by standardize with p; exact racked_off _ _ p]
      exact Link.sink_zero m.ready (mirror_fuel ω v hj).ready
  · intro y q hq
    let f : Link y (room v s) := ★(AddMonoidHom.pi fun i => q (emb s i))
    refine ⟨f,Link.sink_pi hq.1 (fun i => ?_),?_⟩
    · refine (same_sink ?_).mpr (hq.2 _ (h.2 _ (mem s i)))
      standardize; exact ⟨rfl,.refl _⟩
    · standardize
      intro j p
      obtain ⟨i,rfl⟩ := hits s p
      unfold Assign.pre
      rw [racked_at]
      rfl

end OAI.NumberTheory.EllipticRank.Forge
