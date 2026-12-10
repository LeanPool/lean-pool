/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendriteArcAttachments
public import LeanPool.TopologyByExample.Theorems.DendriteFiniteTrees

/-!
# Finite arc covers and the components they meet

A finite union of embedded arcs and singleton sets meets only finitely many
components of any one-point complement. Removing a point from an embedded
interval splits its parameter set into at most two connected pieces. This
finite bound supplies unused branches when extending a finite-tree embedding
at a point of infinite order.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.DendriteTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An interval map parametrizes either an embedded arc or a singleton. -/
def IsArcMap (f : C(I, X)) : Prop := Function.Injective f ∨ (range f).Subsingleton

/-- The space is covered by finitely many actual arcs and singleton sets. -/
def HasFiniteArcCover (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ F : Finset C(I, X), (∀ f ∈ F, IsArcMap f) ∧ ∀ x, ∃ f ∈ F, x ∈ range f

/-- The unit interval has a one-arc cover. -/
theorem hasFiniteArcCover_unitInterval : HasFiniteArcCover I := by
  classical
  refine ⟨{ContinuousMap.id I}, ?_, ?_⟩
  · intro f hf
    have hf' : f = ContinuousMap.id I := Finset.mem_singleton.mp hf
    subst f
    exact Or.inl Function.injective_id
  · intro x
    exact ⟨ContinuousMap.id I, Finset.mem_singleton_self _, x, rfl⟩

/-- A singleton space has a one-piece constant arc cover. -/
theorem hasFiniteArcCover_of_subsingleton [Subsingleton X] [Nonempty X] : HasFiniteArcCover X := by
  classical
  let x : X := Classical.choice inferInstance
  refine ⟨{ContinuousMap.const I x}, ?_, ?_⟩
  · intro f _
    exact Or.inr (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  · intro y
    exact ⟨ContinuousMap.const I x, Finset.mem_singleton_self _, 0, Subsingleton.elim _ _⟩

/-- Injective continuous maps preserve the arc-or-singleton condition. -/
theorem IsArcMap.comp {g : C(I, X)} (hg : IsArcMap g) (f : C(X, Y))
    (hf : Function.Injective f) : IsArcMap (f.comp g) := by
  rcases hg with hg | hg
  · exact Or.inl (hf.comp hg)
  · apply Or.inr
    change (range (f ∘ g)).Subsingleton
    rw [range_comp]
    exact hg.image f

/-- A continuous bijection transports finite arc covers. -/
theorem HasFiniteArcCover.map (hX : HasFiniteArcCover X) (f : C(X, Y))
    (hf : Function.Bijective f) : HasFiniteArcCover Y := by
  classical
  obtain ⟨F, hF, hcover⟩ := hX
  refine ⟨F.image (fun g ↦ f.comp g), ?_, ?_⟩
  · intro g hg
    obtain ⟨g₀, hg₀, he⟩ := Finset.mem_image.mp hg
    subst g
    exact (hF g₀ hg₀).comp f hf.1
  · intro y
    obtain ⟨x, rfl⟩ := hf.2 y
    obtain ⟨g, hg, t, ht⟩ := hcover x
    exact ⟨f.comp g, Finset.mem_image.mpr ⟨g, hg, rfl⟩, t, congrArg f ht⟩

/-- The connected components of a puncture which are met by a specified subset. -/
def componentTrace (c : X) (S : Set X) : Set (ConnectedComponents ({c}ᶜ : Set X)) :=
  ConnectedComponents.mk '' ((Subtype.val : ({c}ᶜ : Set X) → X) ⁻¹' S)

/-- Taking component traces commutes with unions. -/
theorem componentTrace_union (c : X) (S T : Set X) :
    componentTrace c (S ∪ T) = componentTrace c S ∪ componentTrace c T := by
  simp only [componentTrace, preimage_union, image_union]

/-- The punctured point itself makes no contribution to a component trace. -/
theorem componentTrace_diff_singleton (c : X) (S : Set X) :
    componentTrace c (S \ {c}) = componentTrace c S := by
  unfold componentTrace
  congr 1
  ext x
  exact and_iff_left x.property

/-- A finite set meets only finitely many puncture components. -/
theorem finite_componentTrace_of_finite (c : X) {S : Set X} (hS : S.Finite) :
    (componentTrace c S).Finite :=
  (hS.preimage Subtype.val_injective.injOn).image ConnectedComponents.mk

/-- A connected set avoiding the puncture meets at most one component. -/
theorem subsingleton_componentTrace (c : X) {S : Set X} (hS : IsPreconnected S)
    (hc : c ∉ S) : (componentTrace c S).Subsingleton := by
  have hsub : S ⊆ ({c} : Set X)ᶜ := fun x hx he ↦ hc ((mem_singleton_iff.mp he) ▸ hx)
  have hpre : IsPreconnected ((Subtype.val : ({c}ᶜ : Set X) → X) ⁻¹' S) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_inter_range, Subtype.range_val, inter_eq_left.mpr hsub]
    exact hS
  rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩
  exact ConnectedComponents.coe_eq_coe'.mpr (hpre.subset_connectedComponent hy hx)

/-- An embedded arc meets only finitely many components of a one-point complement. -/
theorem finite_componentTrace_arc (c : X) (f : C(I, X)) (hf : Function.Injective f) :
    (componentTrace c (range f)).Finite := by
  by_cases hc : c ∈ range f
  · obtain ⟨t, rfl⟩ := hc
    have he : range f \ {f t} = f '' Iio t ∪ f '' Ioi t := by
      ext x
      constructor
      · rintro ⟨⟨u, rfl⟩, hu⟩
        have hut : u ≠ t := fun h ↦ hu (mem_singleton_iff.mpr (congrArg f h))
        rcases lt_or_gt_of_ne hut with h | h
        · exact Or.inl ⟨u, h, rfl⟩
        · exact Or.inr ⟨u, h, rfl⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨mem_range_self u, fun h ↦
            (ne_of_lt hu) (congrArg Subtype.val (hf (mem_singleton_iff.mp h)))⟩
        · exact ⟨mem_range_self u, fun h ↦
            (ne_of_gt hu) (congrArg Subtype.val (hf (mem_singleton_iff.mp h)))⟩
    rw [← componentTrace_diff_singleton, he, componentTrace_union]
    apply Set.Finite.union
    · apply (subsingleton_componentTrace (f t)
        (isPreconnected_Iio.image f f.continuous.continuousOn) ?_).finite
      rintro ⟨u, hu, huf⟩
      exact (ne_of_lt hu) (congrArg Subtype.val (hf huf))
    · apply (subsingleton_componentTrace (f t)
        (isPreconnected_Ioi.image f f.continuous.continuousOn) ?_).finite
      rintro ⟨u, hu, huf⟩
      exact (ne_of_gt hu) (congrArg Subtype.val (hf huf))
  · exact (subsingleton_componentTrace c (isPreconnected_range f.continuous) hc).finite

/-- An arc or singleton meets only finitely many puncture components. -/
theorem IsArcMap.finite_componentTrace {f : C(I, X)} (hf : IsArcMap f) (c : X) :
    (componentTrace c (range f)).Finite := by
  rcases hf with hf | hf
  · exact finite_componentTrace_arc c f hf
  · exact finite_componentTrace_of_finite c hf.finite

/-- A finite-arc image meets only finitely many components at any puncture of the target. -/
theorem HasFiniteArcCover.finite_componentTrace_image (hX : HasFiniteArcCover X)
    (f : C(X, Y)) (hf : Function.Injective f) (c : Y) :
    (componentTrace c (range f)).Finite := by
  obtain ⟨F, hF, hcover⟩ := hX
  have he : range f = ⋃ g ∈ F, range (f.comp g) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨g, hg, t, ht⟩ := hcover x
      exact mem_iUnion₂.mpr ⟨g, hg, t, congrArg f ht⟩
    · intro hy
      obtain ⟨g, _, t, rfl⟩ := mem_iUnion₂.mp hy
      exact mem_range_self (g t)
  rw [he]
  simp only [componentTrace, preimage_iUnion, image_iUnion]
  exact F.finite_toSet.biUnion fun g hg ↦ ((hF g hg).comp f hf).finite_componentTrace c

/-- A union of two finite arc covers is again a finite arc cover. -/
theorem HasFiniteArcCover.union {S T : Set X} (hS : HasFiniteArcCover S)
    (hT : HasFiniteArcCover T) : HasFiniteArcCover (S ∪ T : Set X) := by
  classical
  obtain ⟨F, hF, hFc⟩ := hS
  obtain ⟨G, hG, hGc⟩ := hT
  let f : C(S, (S ∪ T : Set X)) :=
    ⟨fun x ↦ ⟨x.val, Or.inl x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let g : C(T, (S ∪ T : Set X)) :=
    ⟨fun x ↦ ⟨x.val, Or.inr x.property⟩, continuous_subtype_val.subtype_mk _⟩
  have hf : Function.Injective f := fun _ _ he ↦
    Subtype.ext (congrArg (fun z : (S ∪ T : Set X) ↦ z.val) he)
  have hg : Function.Injective g := fun _ _ he ↦
    Subtype.ext (congrArg (fun z : (S ∪ T : Set X) ↦ z.val) he)
  refine ⟨F.image (fun a ↦ f.comp a) ∪ G.image (fun a ↦ g.comp a), ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
      subst a
      exact (hF b hb).comp f hf
    · obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
      subst a
      exact (hG b hb).comp g hg
  · intro x
    rcases x.property with hx | hx
    · obtain ⟨a, ha, t, ht⟩ := hFc ⟨x.val, hx⟩
      refine ⟨f.comp a, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩), t, ?_⟩
      exact Subtype.ext (congrArg (fun z : S ↦ z.val) ht)
    · obtain ⟨a, ha, t, ht⟩ := hGc ⟨x.val, hx⟩
      refine ⟨g.comp a, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩), t, ?_⟩
      exact Subtype.ext (congrArg (fun z : T ↦ z.val) ht)

/-- Attaching one interval preserves a finite arc cover. -/
theorem HasFiniteArcCover.attachment (hX : HasFiniteArcCover X) (p : X) :
    HasFiniteArcCover (ArcAttachment.Space p) := by
  classical
  obtain ⟨F, hF, hcover⟩ := hX
  refine ⟨insert (ArcAttachment.arm p) (F.image (fun f ↦ (ArcAttachment.base p).comp f)),
    ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with he | hf
    · subst f
      exact Or.inl (ArcAttachment.injective_arm p)
    · obtain ⟨g, hg, he⟩ := Finset.mem_image.mp hf
      subst f
      exact (hF g hg).comp _ (ArcAttachment.injective_base p)
  · intro z
    have hz : z ∈ range (ArcAttachment.base p) ∪ range (ArcAttachment.arm p) :=
      ArcAttachment.range_base_union_range_arm p ▸ mem_univ z
    rcases hz with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨f, hf, t, ht⟩ := hcover x
      exact ⟨(ArcAttachment.base p).comp f,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f, hf, rfl⟩), t,
        congrArg (ArcAttachment.base p) ht⟩
    · exact ⟨ArcAttachment.arm p, Finset.mem_insert_self _ _, t, rfl⟩

variable [T2Space X] [LocallyPathConnectedSpace X] [ArcConnectedSpace X]
variable (hX : NoSimpleClosedCurve X)

include hX in
/-- The intrinsic arc between two points has a one-piece arc cover, including degeneracy. -/
theorem hasFiniteArcCover_arcHull (a b : X) : HasFiniteArcCover (arcHull a b) := by
  by_cases hab : a = b
  · subst b
    rw [arcHull_self]
    exact hasFiniteArcCover_of_subsingleton
  · obtain ⟨p, hp⟩ := ArcConnectedSpace.exists_injective_path a b hab
    have hr := range_eq_arcHull hX p hp
    let f : C(I, arcHull a b) :=
      ⟨fun t ↦ ⟨p t, hr ▸ mem_range_self t⟩, p.continuous.subtype_mk _⟩
    apply hasFiniteArcCover_unitInterval.map f
    refine ⟨fun u v he ↦ hp (congrArg Subtype.val he), ?_⟩
    intro x
    have hx : x.val ∈ range p := by rw [hr]; exact x.property
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, Subtype.ext ht⟩

include hX in
/-- Every rooted finite arc hull has a finite arc cover as an actual subspace. -/
theorem hasFiniteArcCover_finiteArcHull (a : X) (F : Finset X) :
    HasFiniteArcCover (finiteArcHull a F) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [finiteArcHull_empty]
    exact hasFiniteArcCover_of_subsingleton
  | @insert b F _ ih =>
    rw [finiteArcHull_insert]
    exact (hasFiniteArcCover_arcHull hX a b).union ih

end TopologyByExample.DendriteTheory
