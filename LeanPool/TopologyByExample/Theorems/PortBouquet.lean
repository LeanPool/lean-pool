/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PortAdjunction
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart02
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import Mathlib.Topology.Constructions.SumProd

/-!
# Replacing a port with a closed subspace

One distinguished port is replaced by a space of attachment points. The other
ports are common to all copies, and projection to the model copy is continuous.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology Function

namespace TopologyByExample.PortBouquet

variable {Y : Type*} {P : Set Y}

/-- The shared ports, with the distinguished point omitted. -/
structure Other (p : P) where
  /-- The port in the model copy. -/
  point : P
  /-- This port is shared by all copies. -/
  ne : point ≠ p

instance (p : P) : TopologicalSpace (Other p) := ⊥
instance (p : P) : DiscreteTopology (Other p) := ⟨rfl⟩

variable (B : Type*) (p : P)

/-- The attachment map on the ports of the copy indexed by `b`. -/
def attach (b : B) (q : P) : B ⊕ Other p := by
  classical
  exact if h : q = p then Sum.inl b else Sum.inr ⟨q, h⟩

/-- The bouquet over `B` obtained by replacing `p` with `B`. -/
abbrev Space := PortAdjunction B (B ⊕ Other p) P (attach B p)

/-- The inclusion of the replacement fibre. -/
def base (b : B) : Space B p := .spine (.inl b)

/-- The point at a shared port. -/
def shared (q : Other p) : Space B p := .spine (.inr q)

/-- A copy of the model space at a point of the base. -/
abbrev copy (b : B) : Y → Space B p := PortAdjunction.copy b

theorem copy_base (b : B) : copy B p b p.val = base B p b := by
  simp [copy, attach, base]

theorem copy_shared (b : B) (q : Other p) :
    copy B p b q.point.val = shared B p q := by simp [copy, attach, shared, q.ne]

/-- Collapse all copies coordinatewise to the model space. -/
def project : Space B p → Y
  | .spine (.inl _) => p.val
  | .spine (.inr q) => q.point.val
  | .bulk _ y => y.val

@[simp] theorem project_copy (b : B) (y : Y) : project B p (copy B p b y) = y := by
  classical
  by_cases h : y ∈ P
  · let q : P := ⟨y, h⟩
    by_cases he : q = p
    · rw [show y = p.val from congrArg Subtype.val he, copy_base]
      rfl
    · rw [show y = (Other.mk q he).point.val from rfl, copy_shared]
      rfl
  · rw [show y = (⟨y, h⟩ : ↥Pᶜ).val from rfl, copy, PortAdjunction.copy_nonport]
    rfl

/-- Each model copy is injected into the bouquet. -/
theorem injective_copy (b : B) : Injective (copy B p b) :=
  (show LeftInverse (project B p) (copy B p b) from project_copy B p b).injective

instance [Nonempty B] : Nonempty (Space B p) := ⟨base B p (Classical.arbitrary B)⟩

instance [Nonempty B] [Nontrivial Y] : Nontrivial (Space B p) :=
  (injective_copy B p (Classical.arbitrary B)).nontrivial

/-- The model copies cover the bouquet. -/
theorem exists_copy [Nonempty B] (x : Space B p) : ∃ b y, copy B p b y = x := by
  cases x with
  | spine z =>
    cases z with
    | inl b => exact ⟨b, _, copy_base B p b⟩
    | inr q => exact ⟨Classical.arbitrary B, _, copy_shared B p _ q⟩
  | bulk b y => exact ⟨b, y.val, PortAdjunction.copy_nonport b y⟩

variable [TopologicalSpace B] [TopologicalSpace Y]

/-- Projection to the model copy is continuous. -/
@[fun_prop] theorem continuous_project : Continuous (project B p) := by
  apply PortAdjunction.continuous_iff.mpr
  constructor
  · exact continuous_sum_dom.mpr ⟨continuous_const, continuous_of_discreteTopology⟩
  · intro b
    simpa only [show project B p ∘ copy B p b = id from funext (project_copy B p b)] using
      (continuous_id : Continuous (id : Y → Y))

/-- The replacement fibre embeds as a closed subspace. -/
theorem isClosedEmbedding_base (hP : ∀ s ⊆ P, IsClosed s) : IsClosedEmbedding (base B p) :=
  (PortAdjunction.isClosedEmbedding_spine hP).comp IsClosedEmbedding.inl

omit [TopologicalSpace B] [TopologicalSpace Y] in
/-- A shared port has a singleton fibre. -/
theorem eq_shared_of_project_eq (q : Other p) {x : Space B p}
    (h : project B p x = q.point.val) : x = shared B p q := by
  cases x with
  | spine z =>
    cases z with
    | inl b => exact False.elim (q.ne (Subtype.ext h.symm))
    | inr r =>
      have hr : r.point = q.point := Subtype.ext h
      cases r
      cases q
      cases hr
      rfl
  | bulk b y =>
    change y.val = q.point.val at h
    exact False.elim (y.property (h ▸ q.point.property))

/-- A fibre outside the ports has the discrete topology. -/
theorem discrete_fiber_nonport (hP : IsClosed P) (y : Y) (hy : y ∉ P) :
    DiscreteTopology ↥(project B p ⁻¹' {y}) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  rintro ⟨x, hx⟩
  change project B p x = y at hx
  cases x with
  | spine z =>
    cases z with
    | inl b => exact False.elim (hy (hx ▸ p.property))
    | inr q => exact False.elim (hy (hx ▸ q.point.property))
  | bulk b v =>
    have hopen := (PortAdjunction.isOpen_range_bulk (attach := attach B p) hP b).preimage
      (continuous_subtype_val (p := fun w : Space B p ↦ w ∈ project B p ⁻¹' {y}))
    convert hopen using 1
    ext w
    constructor
    · rintro rfl
      exact ⟨v, rfl⟩
    · rintro ⟨u, hu⟩
      apply Subtype.ext
      rw [← hu]
      have huv : u = v := Subtype.ext <| calc
        u.val = project B p w.val := congrArg (project B p) hu
        _ = y := w.property
        _ = v.val := hx.symm
      rw [huv]

/-- Replacing a port by a totally disconnected space gives a projection with
totally disconnected fibres. -/
theorem isTotallyDisconnected_fiber [TotallyDisconnectedSpace B] (hP : ∀ s ⊆ P, IsClosed s)
    (y : Y) : IsTotallyDisconnected (project B p ⁻¹' {y}) := by
  by_cases hy : y ∈ P
  · by_cases he : (⟨y, hy⟩ : P) = p
    · have hsub : project B p ⁻¹' {y} ⊆ range (base B p) := by
        rintro x (hx : project B p x = y)
        cases x with
        | spine z =>
          cases z with
          | inl b => exact ⟨b, rfl⟩
          | inr q => exact False.elim (q.ne ((Subtype.ext hx).trans he))
        | bulk b v =>
          change v.val = y at hx
          exact False.elim (v.property (hx ▸ hy))
      exact fun s hs ↦ ((isClosedEmbedding_base B p hP).isEmbedding.isTotallyDisconnected_range.mpr
        inferInstance) s (hs.trans hsub)
    · let q := Other.mk ⟨y, hy⟩ he
      intro s hs _ a ha b hb
      exact (eq_shared_of_project_eq B p q (hs ha)).trans
        (eq_shared_of_project_eq B p q (hs hb)).symm
  · let := discrete_fiber_nonport B p (hP P Subset.rfl) y hy
    exact totallyDisconnectedSpace_subtype_iff.mp inferInstance

/-- Finite punctures are preconnected whenever they are preconnected in the model copy. -/
theorem isPreconnected_compl_finite [Nonempty B] (hinf : P.Infinite)
    (hc : ∀ f : Set Y, f.Finite → IsPreconnected fᶜ)
    (F : Set (Space B p)) (hF : F.Finite) : IsPreconnected Fᶜ := by
  let C (b : B) := copy B p b '' (copy B p b ⁻¹' F)ᶜ
  have hcov : (⋃ b, C b) = Fᶜ := by
    ext x
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, y, hy, rfl⟩
      exact hy
    · intro hx
      obtain ⟨b, y, rfl⟩ := exists_copy B p x
      exact mem_iUnion.mpr ⟨b, y, hx, rfl⟩
  rw [← hcov]
  apply isPreconnected_iUnion
  · obtain ⟨y, hy, hn⟩ := hinf.exists_notMem_finite ((hF.image (project B p)).insert p.val)
    let q : Other p := ⟨⟨y, hy⟩, fun he ↦ hn (Or.inl (congrArg Subtype.val he))⟩
    refine ⟨shared B p q, mem_iInter.mpr fun b ↦ ⟨y, ?_, copy_shared B p b q⟩⟩
    intro hf
    exact hn (Or.inr ⟨_, hf, project_copy B p b y⟩)
  · intro b
    exact (hc _ (hF.preimage (injective_copy B p b).injOn)).image _
      (PortAdjunction.continuous_copy b).continuousOn

/-- An intersecting core away from the distinguished point transfers biconnectedness;
finite punctures of the bouquet rule out dispersion points. -/
theorem biconnected_no_dispersion [Nonempty B] [TotallyDisconnectedSpace B]
    (hP : ∀ s ⊆ P, IsClosed s) (hinf : P.Infinite)
    (hc : ∀ f : Set Y, f.Finite → IsPreconnected fᶜ)
    (hi : ∀ A D : Set Y, IsPreconnected A → IsPreconnected D →
      ¬A.Subsingleton → ¬D.Subsingleton → (A ∩ D ∩ (P \ {p.val})).Nonempty) :
    BiconnectedSpace (Space B p) ∧ ¬HasDispersionPoint (Space B p) := by
  have hconn := isPreconnected_compl_finite B p hinf hc
  let : PreconnectedSpace (Space B p) := ⟨by simpa using hconn ∅ finite_empty⟩
  let : Infinite P := hinf.to_subtype
  let : Infinite Y := Infinite.of_injective ((↑) : P → Y) Subtype.val_injective
  let : Infinite (Space B p) := Infinite.of_injective _ (injective_copy B p (Classical.arbitrary B))
  refine ⟨biconnectedSpace_of_core_intersection (continuous_project B p)
    (isTotallyDisconnected_fiber B p hP) _ ?_ hi,
    not_hasDispersionPoint_of_preconnected_punctures fun x ↦ hconn {x} (finite_singleton x)⟩
  rintro y ⟨hy, hne⟩ a ha b hb
  let q : Other p := ⟨⟨y, hy⟩, fun he ↦ hne (congrArg Subtype.val he)⟩
  exact (eq_shared_of_project_eq B p q ha).trans (eq_shared_of_project_eq B p q hb).symm

/-- A nonconstant continuous real-valued function on the model copy pulls back to the bouquet. -/
theorem not_stronglyConnectedSpace [Nonempty B] (h : ¬StronglyConnectedSpace Y) :
    ¬StronglyConnectedSpace (Space B p) := by
  intro H
  apply h
  constructor
  intro f x y
  let g : C(Space B p, ℝ) := ⟨f ∘ project B p, f.continuous.comp (continuous_project B p)⟩
  let b := Classical.arbitrary B
  simpa [g] using H.apply_eq_apply g (copy B p b x) (copy B p b y)

end TopologyByExample.PortBouquet
