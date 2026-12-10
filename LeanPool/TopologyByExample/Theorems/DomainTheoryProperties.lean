/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Sober
public import Mathlib.Topology.Specialization
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.Prespectral
public import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance

/-!
# Properties for the non-Hausdorff topology and domain theory study

This file defines the eleven topological properties added for the non-Hausdorff topology and
domain theory study (nine new classes alongside Mathlib's `PrespectralSpace` and
`TopologicalSpace.NoetherianSpace`), together with the elementary theory of the specialisation
preorder, open-set saturation, and homeomorphism invariance across arbitrary universes.

## Main definitions

* `TopologyByExample.SpecLE`: the specialisation preorder `x ≤_τ y ↔ x ∈ closure {y}`.
* `TopologyByExample.IsSpecLUB`: least upper bound with respect to `SpecLE`.
* `TopologyByExample.saturation` and `TopologyByExample.IsSaturated`: intersection of all open
  supersets (equivalently upward-closed under `SpecLE`).
* `TopologyByExample.WayBelowOpen`: the way-below relation `V ≪ U` in the open-set lattice.
* `TopologyByExample.TDSpace`: every singleton is locally closed ($T_D$).
* `TopologyByExample.DSpace`: $T_0$ monotone convergence space ($d$-space).
* `TopologyByExample.WellFilteredSpace`: filtered intersections of compact saturated sets.
* `TopologyByExample.SoberSpace`: $T_0$ and quasi-sober (`QuasiSober X` and `T0Space X`).
* `TopologyByExample.ScottTopologySpace`: topology equals the Scott topology of `SpecLE`.
* `TopologyByExample.BSpace`: basis of open principal upper sets (Erné's $B$-space).
* `TopologyByExample.CSpace`: locally supercompact (Erné's $C$-space).
* `TopologyByExample.CoreCompactSpace`: continuous open-set lattice (exponentiable in `Top`).
* `TopologyByExample.CoherentSpace`: binary intersections of compact saturated sets are compact.

## Main statements

* `TopologyByExample.Homeomorph.tdSpace_iff`, `dSpace_iff`, `wellFilteredSpace_iff`,
  `soberSpace_iff`, `scottTopologySpace_iff`, `bSpace_iff`, `cSpace_iff`, `coreCompactSpace_iff`,
  `prespectralSpace_iff`, `coherentSpace_iff`, `noetherianSpace_iff`: invariance under
  homeomorphism across arbitrary universes.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

universe u v

/-! ### Specialisation preorder and open-set saturation -/

section BasicAPI

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The specialisation preorder `x ≤_τ y`, defined by `x ∈ closure {y}`.
Equivalently, every open set containing `x` also contains `y` (Mathlib's `y ⤳ x`). -/
def SpecLE (x y : X) : Prop := x ∈ closure ({y} : Set X)

/-- `SpecLE x y` is equivalent to Mathlib's `y ⤳ x`. -/
theorem specLE_iff_specializes {x y : X} : SpecLE x y ↔ y ⤳ x :=
  specializes_iff_mem_closure.symm

/-- `SpecLE x y` holds iff every open set containing `x` contains `y`. -/
theorem specLE_iff_forall_isOpen {x y : X} :
    SpecLE x y ↔ ∀ U : Set X, IsOpen U → x ∈ U → y ∈ U := by
  rw [specLE_iff_specializes, specializes_iff_forall_open]

/-- `SpecLE` is reflexive. -/
theorem specLE_refl (x : X) : SpecLE x x := subset_closure rfl

/-- `SpecLE` is transitive. -/
theorem SpecLE.trans {x y z : X} (hxy : SpecLE x y) (hyz : SpecLE y z) : SpecLE x z :=
  specLE_iff_specializes.2 ((specLE_iff_specializes.1 hyz).trans (specLE_iff_specializes.1 hxy))

/-- In a $T_0$ space, `SpecLE` is antisymmetric. -/
theorem SpecLE.antisymm [T0Space X] {x y : X} (hxy : SpecLE x y) (hyx : SpecLE y x) : x = y :=
  ((specLE_iff_specializes.1 hyx).antisymm (specLE_iff_specializes.1 hxy)).eq

/-- `SpecLE` is preserved by continuous maps. -/
theorem SpecLE.map {f : X → Y} (hf : Continuous f) {x y : X} (h : SpecLE x y) :
    SpecLE (f x) (f y) :=
  specLE_iff_specializes.2 ((specLE_iff_specializes.1 h).map hf)

/-- `SpecLE` is preserved and reflected by homeomorphisms. -/
theorem Homeomorph.specLE_iff (e : X ≃ₜ Y) {x y : X} :
    SpecLE (e x) (e y) ↔ SpecLE x y :=
  ⟨fun h ↦ by simpa using h.map e.symm.continuous, fun h ↦ h.map e.continuous⟩

/-- Least upper bound of a set `D` with respect to the specialisation preorder `SpecLE`. -/
def IsSpecLUB (D : Set X) (s : X) : Prop :=
  (∀ d ∈ D, SpecLE d s) ∧ ∀ u : X, (∀ d ∈ D, SpecLE d u) → SpecLE s u

/-- Least upper bounds with respect to `SpecLE` are unique in a $T_0$ space. -/
theorem IsSpecLUB.eq [T0Space X] {D : Set X} {s t : X}
    (hs : IsSpecLUB D s) (ht : IsSpecLUB D t) : s = t :=
  (hs.2 t ht.1).antisymm (ht.2 s hs.1)

/-- The saturation of a set `S`: the intersection of all open sets containing `S`. -/
def saturation (S : Set X) : Set X := ⋂₀ {U : Set X | IsOpen U ∧ S ⊆ U}

/-- A set is *saturated* if it equals the intersection of all open sets containing it. -/
def IsSaturated (S : Set X) : Prop := saturation S = S

/-- Every set is contained in its saturation. -/
theorem subset_saturation (S : Set X) : S ⊆ saturation S :=
  fun _ hx _ hU ↦ hU.2 hx

/-- A point lies in `saturation S` iff it lies above some element of `S` in `SpecLE`. -/
theorem mem_saturation_iff {S : Set X} {y : X} :
    y ∈ saturation S ↔ ∃ x ∈ S, SpecLE x y := by
  constructor
  · intro hy
    by_contra h
    push Not at h
    have hsub : S ⊆ (closure ({y} : Set X))ᶜ := fun x hx ↦ h x hx
    have hmem := hy (closure ({y} : Set X))ᶜ ⟨isClosed_closure.isOpen_compl, hsub⟩
    exact hmem (subset_closure rfl)
  · rintro ⟨x, hx, hxy⟩ U ⟨hU, hSU⟩
    exact specLE_iff_forall_isOpen.1 hxy U hU (hSU hx)

/-- The saturation of a singleton `{y}` is the principal upper set `{z | SpecLE y z}`. -/
theorem saturation_singleton_eq (y : X) : saturation ({y} : Set X) = {z : X | SpecLE y z} := by
  ext z
  simp [mem_saturation_iff]

/-- Every point lies in the saturation of its singleton. -/
theorem mem_saturation_singleton (y : X) : y ∈ saturation ({y} : Set X) :=
  subset_saturation {y} rfl

/-- A set is saturated iff it is upward-closed under `SpecLE`. -/
theorem isSaturated_iff_forall_specLE {S : Set X} :
    IsSaturated S ↔ ∀ x ∈ S, ∀ y : X, SpecLE x y → y ∈ S := by
  constructor
  · intro hS x hx y hxy
    rw [← hS]
    exact mem_saturation_iff.2 ⟨x, hx, hxy⟩
  · intro h
    refine subset_antisymm ?_ (subset_saturation S)
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_saturation_iff.1 hy
    exact h x hx y hxy

/-- Every open set is saturated. -/
theorem IsOpen.isSaturated {U : Set X} (hU : IsOpen U) : IsSaturated U :=
  isSaturated_iff_forall_specLE.2 fun _ hx _ hxy ↦ specLE_iff_forall_isOpen.1 hxy U hU hx

/-- The saturation of any set is saturated. -/
theorem isSaturated_saturation (S : Set X) : IsSaturated (saturation S) :=
  isSaturated_iff_forall_specLE.2 fun _ hx _ hxy ↦ by
    obtain ⟨a, ha, hax⟩ := mem_saturation_iff.1 hx
    exact mem_saturation_iff.2 ⟨a, ha, hax.trans hxy⟩

/-- The intersection of two saturated sets is saturated. -/
theorem IsSaturated.inter {S T : Set X} (hS : IsSaturated S) (hT : IsSaturated T) :
    IsSaturated (S ∩ T) :=
  isSaturated_iff_forall_specLE.2 fun _ hx _ hxy ↦
    ⟨isSaturated_iff_forall_specLE.1 hS _ hx.1 _ hxy,
      isSaturated_iff_forall_specLE.1 hT _ hx.2 _ hxy⟩

/-- Any intersection of saturated sets is saturated. -/
theorem isSaturated_sInter {𝒮 : Set (Set X)} (h : ∀ S ∈ 𝒮, IsSaturated S) :
    IsSaturated (⋂₀ 𝒮) :=
  isSaturated_iff_forall_specLE.2 fun _ hx _ hxy S hS ↦
    isSaturated_iff_forall_specLE.1 (h S hS) _ (hx S hS) _ hxy

/-- The union of two saturated sets is saturated. -/
theorem IsSaturated.union {S T : Set X} (hS : IsSaturated S) (hT : IsSaturated T) :
    IsSaturated (S ∪ T) :=
  isSaturated_iff_forall_specLE.2 fun _ hx _ hxy ↦
    hx.elim (fun h ↦ Or.inl (isSaturated_iff_forall_specLE.1 hS _ h _ hxy))
      (fun h ↦ Or.inr (isSaturated_iff_forall_specLE.1 hT _ h _ hxy))

/-- Every principal upper set `saturation {y}` is compact (even supercompact). -/
theorem isCompact_saturation_singleton (y : X) : IsCompact (saturation ({y} : Set X)) := by
  refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
  have hy : y ∈ ⋃ i, U i := hcov (mem_saturation_singleton y)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  refine ⟨{i}, fun z hz ↦ ?_⟩
  have hyz : SpecLE y z := by simpa [saturation_singleton_eq] using hz
  exact mem_biUnion (Finset.mem_singleton_self i) (specLE_iff_forall_isOpen.1 hyz (U i) (hU i) hi)

/-- The saturation of a compact set is compact. -/
theorem IsCompact.saturation {K : Set X} (hK : IsCompact K) : IsCompact (saturation K) := by
  refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
  have hKcov : K ⊆ ⋃ i, U i := (subset_saturation K).trans hcov
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hKcov
  refine ⟨t, fun z hz ↦ ?_⟩
  obtain ⟨x, hx, hxz⟩ := mem_saturation_iff.1 hz
  have hopen : IsOpen (⋃ i ∈ t, U i) := isOpen_biUnion fun i _ ↦ hU i
  exact specLE_iff_forall_isOpen.1 hxz _ hopen (ht hx)

/-- Saturation commutes with homeomorphisms. -/
theorem Homeomorph.image_saturation (e : X ≃ₜ Y) (S : Set X) :
    e '' saturation S = saturation (e '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hax⟩ := mem_saturation_iff.1 hx
    exact mem_saturation_iff.2 ⟨e a, ⟨a, ha, rfl⟩, hax.map e.continuous⟩
  · intro hy
    obtain ⟨b, ⟨a, ha, rfl⟩, hby⟩ := mem_saturation_iff.1 hy
    refine ⟨e.symm y, mem_saturation_iff.2 ⟨a, ha, ?_⟩, e.apply_symm_apply y⟩
    have := hby.map e.symm.continuous
    simpa using this

/-- Homeomorphisms preserve and reflect saturation of sets. -/
theorem Homeomorph.isSaturated_image_iff (e : X ≃ₜ Y) {S : Set X} :
    IsSaturated (e '' S) ↔ IsSaturated S := by
  simp only [IsSaturated, ← Homeomorph.image_saturation e S, e.injective.image_injective.eq_iff]

/-- A set `U` is Scott-open with respect to the specialisation preorder of `X` if it is saturated
and meets every nonempty directed set whose specialisation least upper bound lies in `U`. -/
def IsScottOpenSpec (U : Set X) : Prop :=
  IsSaturated U ∧ ∀ D : Set X, D.Nonempty → DirectedOn SpecLE D →
    ∀ s : X, IsSpecLUB D s → s ∈ U → (D ∩ U).Nonempty

/-- The way-below relation `V ≪ U` in the open-set lattice of `X`: `V ⊆ U` and every open cover
of `U` has a finite subcover of `V`. -/
def WayBelowOpen (V U : Set X) : Prop :=
  V ⊆ U ∧ ∀ 𝒰 : Set (Set X), (∀ W ∈ 𝒰, IsOpen W) → U ⊆ ⋃₀ 𝒰 →
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ V ⊆ ⋃₀ ℱ

end BasicAPI

/-! ### The nine new property classes -/

/-- A topological space is $T_D$ if every singleton is locally closed (the intersection of an open
set and a closed set). -/
class TDSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every singleton is locally closed. -/
  isLocallyClosed_singleton : ∀ x : X, IsLocallyClosed ({x} : Set X)

/-- A topological space is a $d$-space (or *monotone convergence space*) if it is $T_0$ and every
nonempty directed subset under the specialisation order has a least upper bound lying in its
closure (equivalently, to which it converges). -/
class DSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- A $d$-space is $T_0$. -/
  t0 : T0Space X
  /-- Every nonempty directed subset has a specialisation least upper bound in its closure. -/
  exists_lub_and_mem_closure : ∀ D : Set X, D.Nonempty → DirectedOn SpecLE D →
    ∃ s : X, IsSpecLUB D s ∧ s ∈ closure D

/-- A topological space is *well-filtered* if whenever a nonempty filtered family of compact
saturated sets has intersection contained in an open set `U`, some member of the family is already
contained in `U`. -/
class WellFilteredSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Filtered intersections of compact saturated sets are reflected by open supersets. -/
  exists_subset_of_sInter_subset :
    ∀ (𝒦 : Set (Set X)), 𝒦.Nonempty → DirectedOn (· ⊇ ·) 𝒦 →
      (∀ K ∈ 𝒦, IsCompact K ∧ IsSaturated K) →
      ∀ U : Set X, IsOpen U → ⋂₀ 𝒦 ⊆ U → ∃ K ∈ 𝒦, K ⊆ U

/-- A topological space is *sober* if it is $T_0$ and every nonempty irreducible closed subset is
the closure of a (necessarily unique) point. -/
class SoberSpace (X : Type u) [TopologicalSpace X] : Prop extends QuasiSober X, T0Space X

/-- A topological space has the *Scott topology* if its open sets are precisely the Scott-open sets
of its own specialisation preorder. -/
class ScottTopologySpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Open sets coincide with Scott-open sets of the specialisation preorder. -/
  isOpen_iff_isScottOpenSpec : ∀ U : Set X, IsOpen U ↔ IsScottOpenSpec U

/-- A topological space is a $B$-space (Erné) if the open principal upper sets
`{saturation {y} | IsOpen (saturation {y})}` form a basis for the topology. -/
class BSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every open neighbourhood of `x` contains an open principal upper set containing `x`. -/
  exists_open_saturation :
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ y ∈ U, IsOpen (saturation ({y} : Set X)) ∧
      x ∈ saturation ({y} : Set X)

/-- A topological space is a $C$-space (Erné; also *locally supercompact*) if for every open set
`U` and every `x ∈ U`, there exists `y ∈ U` with `x ∈ interior (saturation {y})`. -/
class CSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every open neighbourhood of `x` contains a principal upper set whose interior contains `x`. -/
  exists_mem_interior_saturation :
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ y ∈ U, x ∈ interior (saturation ({y} : Set X))

/-- A topological space is *core-compact* if its open-set lattice is continuous: every point in an
open set `U` lies in an open set `V ≪ U`. -/
class CoreCompactSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every open set is a union of open sets way-below it. -/
  exists_wayBelowOpen :
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ WayBelowOpen V U

/-- A topological space is *coherent* if the intersection of any two compact saturated subsets is
compact. -/
class CoherentSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Binary intersections of compact saturated subsets are compact. -/
  isCompact_inter :
    ∀ K₁ K₂ : Set X, IsCompact K₁ → IsSaturated K₁ →
      IsCompact K₂ → IsSaturated K₂ → IsCompact (K₁ ∩ K₂)

/-! ### Subsingleton instances -/

section Subsingleton

variable {X : Type u} [TopologicalSpace X] [Subsingleton X]

instance (priority := low) instTDSpaceOfSubsingleton : TDSpace X where
  isLocallyClosed_singleton x := (isClosed_discrete ({x} : Set X)).isLocallyClosed

instance (priority := low) instDSpaceOfSubsingleton : DSpace X where
  t0 := inferInstance
  exists_lub_and_mem_closure := fun _ ⟨x, hx⟩ _ ↦
    ⟨x, ⟨fun d _ ↦ Subsingleton.elim d x ▸ specLE_refl x,
      fun u _ ↦ Subsingleton.elim x u ▸ specLE_refl u⟩, subset_closure hx⟩

instance (priority := low) instWellFilteredSpaceOfSubsingleton : WellFilteredSpace X where
  exists_subset_of_sInter_subset := fun 𝒦 ⟨K₀, hK₀⟩ _ _ U _ hsub ↦ by
    by_cases hne : (⋂₀ 𝒦).Nonempty
    · obtain ⟨x, hx⟩ := hne
      refine ⟨K₀, hK₀, fun y _ ↦ ?_⟩
      exact Subsingleton.elim y x ▸ hsub hx
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      by_cases hK : K₀.Nonempty
      · obtain ⟨x, hx⟩ := hK
        have : x ∉ ⋂₀ 𝒦 := by simp [hne]
        rw [mem_sInter] at this
        push Not at this
        obtain ⟨K₁, hK₁, hxK₁⟩ := this
        refine ⟨K₁, hK₁, fun y hy ↦ (hxK₁ (Subsingleton.elim x y ▸ hy)).elim⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hK
        exact ⟨K₀, hK₀, hK ▸ empty_subset U⟩

instance (priority := low) instSoberSpaceOfSubsingleton : SoberSpace X where
  sober h _ := by
    obtain ⟨x, hx⟩ := h.nonempty
    refine ⟨x, subset_antisymm ?_ (fun y _ ↦ Subsingleton.elim y x ▸ subset_closure rfl)⟩
    intro y _
    exact Subsingleton.elim y x ▸ hx

instance (priority := low) instScottTopologySpaceOfSubsingleton : ScottTopologySpace X where
  isOpen_iff_isScottOpenSpec U := by
    constructor
    · intro hU
      refine ⟨IsOpen.isSaturated hU, fun D ⟨d, hd⟩ _ s _ hs ↦ ⟨d, hd, Subsingleton.elim d s ▸ hs⟩⟩
    · intro _
      exact isOpen_discrete U

instance (priority := low) instBSpaceOfSubsingleton : BSpace X where
  exists_open_saturation _ _ x hx :=
    ⟨x, hx, isOpen_discrete _, mem_saturation_singleton x⟩

instance (priority := low) instCSpaceOfSubsingleton : CSpace X where
  exists_mem_interior_saturation _ _ x hx := by
    refine ⟨x, hx, ?_⟩
    rw [(isOpen_discrete (saturation ({x} : Set X))).interior_eq]
    exact mem_saturation_singleton x

instance (priority := low) instCoreCompactSpaceOfSubsingleton : CoreCompactSpace X where
  exists_wayBelowOpen U hU x hx :=
    ⟨U, hU, hx, subset_rfl, fun 𝒰 _ hcov ↦ by
      obtain ⟨W, hW𝒰, hxW⟩ := mem_sUnion.1 (hcov hx)
      refine ⟨{W}, singleton_subset_iff.2 hW𝒰, finite_singleton W, fun y _ ↦ ?_⟩
      exact mem_sUnion.2 ⟨W, mem_singleton W, Subsingleton.elim y x ▸ hxW⟩⟩

instance (priority := low) instCoherentSpaceOfSubsingleton : CoherentSpace X where
  isCompact_inter _ _ _ _ _ _ := (Set.toFinite _).isCompact

end Subsingleton

/-! ### Bridge to Mathlib's `Topology.IsScott` -/

section ScottBridge

variable {X : Type u} [TopologicalSpace X]

/-- `ScottTopologySpace X` is equivalent to Mathlib's `Topology.IsScott` on `X` equipped with
its own specialisation preorder `specializationPreorder X`. -/
theorem scottTopologySpace_iff_isScott :
    ScottTopologySpace X ↔
      letI : Preorder X := specializationPreorder X
      Topology.IsScott X Set.univ := by
  let : Preorder X := specializationPreorder X
  have hle : ∀ a b : X, a ≤ b ↔ SpecLE a b := fun _ _ ↦ specializes_iff_mem_closure
  constructor
  · intro h
    refine ⟨TopologicalSpace.ext (funext fun U ↦ propext ?_)⟩
    rw [h.isOpen_iff_isScottOpenSpec]
    change IsScottOpenSpec U ↔
      IsUpperSet U ∧ ∀ ⦃d : Set X⦄, d ∈ (Set.univ : Set (Set X)) → d.Nonempty →
        DirectedOn (· ≤ ·) d → ∀ ⦃a : X⦄, IsLUB d a → a ∈ U → ∃ b ∈ d, Ici b ∩ d ⊆ U
    constructor
    · rintro ⟨hsat, hdir⟩
      have hup : IsUpperSet U := fun a b hab ha ↦
        isSaturated_iff_forall_specLE.1 hsat a ha b ((hle a b).1 hab)
      refine ⟨hup, fun d _ hdne hddir a ha haU ↦ ?_⟩
      have hlub : IsSpecLUB d a := ⟨fun x hx ↦ (hle x a).1 (ha.1 hx),
        fun u hu ↦ (hle a u).1 (ha.2 fun x hx ↦ (hle x u).2 (hu x hx))⟩
      obtain ⟨b, hbd, hbU⟩ := hdir d hdne (hddir.mono fun _ _ h' ↦ (hle _ _).1 h') a hlub haU
      exact ⟨b, hbd, fun c hc ↦ hup hc.1 hbU⟩
    · rintro ⟨hup, hdir⟩
      refine ⟨isSaturated_iff_forall_specLE.2 fun a ha b hab ↦ hup ((hle a b).2 hab) ha,
        fun D hDne hDdir s hs hsU ↦ ?_⟩
      have hlub : IsLUB D s := ⟨fun x hx ↦ (hle x s).2 (hs.1 x hx),
        fun u hu ↦ (hle s u).2 (hs.2 u fun x hx ↦ (hle x u).1 (hu hx))⟩
      obtain ⟨b, hbD, hbsub⟩ :=
        hdir (mem_univ D) hDne (hDdir.mono fun _ _ h' ↦ (hle _ _).2 h') hlub hsU
      exact ⟨b, hbD, hbsub ⟨mem_Ici.2 le_rfl, hbD⟩⟩
  · intro h
    refine ⟨fun U ↦ ?_⟩
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
    constructor
    · rintro ⟨hup, hdir⟩
      refine ⟨isSaturated_iff_forall_specLE.2 fun a ha b hab ↦ hup ((hle a b).2 hab) ha,
        fun D hDne hDdir s hs hsU ↦ ?_⟩
      have hlub : IsLUB D s := ⟨fun x hx ↦ (hle x s).2 (hs.1 x hx),
        fun u hu ↦ (hle s u).2 (hs.2 u fun x hx ↦ (hle x u).1 (hu hx))⟩
      exact hdir (mem_univ D) hDne (hDdir.mono fun _ _ h' ↦ (hle _ _).2 h') hlub hsU
    · rintro ⟨hsat, hdir⟩
      refine ⟨fun a b hab ha ↦ isSaturated_iff_forall_specLE.1 hsat a ha b ((hle a b).1 hab),
        fun D _ hDne hDdir s hs hsU ↦ ?_⟩
      have hlub : IsSpecLUB D s := ⟨fun x hx ↦ (hle x s).1 (hs.1 hx),
        fun u hu ↦ (hle s u).1 (hs.2 fun x hx ↦ (hle x u).2 (hu x hx))⟩
      exact hdir D hDne (hDdir.mono fun _ _ h' ↦ (hle _ _).1 h') s hlub hsU

end ScottBridge

/-! ### Homeomorphism invariance for all eleven properties -/

namespace Homeomorph

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private theorem tdSpace_of (e : X ≃ₜ Y) (h : TDSpace X) : TDSpace Y where
  isLocallyClosed_singleton y := by
    have hlc := h.isLocallyClosed_singleton (e.symm y)
    have hpre := hlc.preimage e.symm.continuous
    convert hpre using 1
    ext z
    simp [e.symm_apply_eq]

/-- Being a $T_D$ space is invariant under homeomorphism. -/
theorem tdSpace_iff (e : X ≃ₜ Y) : TDSpace X ↔ TDSpace Y :=
  ⟨tdSpace_of e, tdSpace_of e.symm⟩

private theorem dSpace_of (e : X ≃ₜ Y) (h : DSpace X) : DSpace Y where
  t0 := (t0Space_iff e).1 h.t0
  exists_lub_and_mem_closure D hDne hDdir := by
    let D' : Set X := e.symm '' D
    have hD'ne : D'.Nonempty := hDne.image e.symm
    have hD'dir : DirectedOn SpecLE D' := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨e.symm c, ⟨c, hc, rfl⟩, hac.map e.symm.continuous, hbc.map e.symm.continuous⟩
    obtain ⟨s, hs, hscl⟩ := h.exists_lub_and_mem_closure D' hD'ne hD'dir
    refine ⟨e s, ⟨fun d hd ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
    · have := (hs.1 (e.symm d) ⟨d, hd, rfl⟩).map e.continuous
      simpa using this
    · have hle : SpecLE s (e.symm u) :=
        hs.2 (e.symm u) fun x hx ↦ by
          obtain ⟨d, hd, rfl⟩ := hx
          exact (hu d hd).map e.symm.continuous
      simpa using hle.map e.continuous
    · have := image_closure_subset_closure_image e.continuous ⟨s, hscl, rfl⟩
      have himg : e '' D' = D := by
        ext y
        simp [D']
      rwa [himg] at this

/-- Being a $d$-space is invariant under homeomorphism. -/
theorem dSpace_iff (e : X ≃ₜ Y) : DSpace X ↔ DSpace Y :=
  ⟨dSpace_of e, dSpace_of e.symm⟩

private theorem wellFilteredSpace_of (e : X ≃ₜ Y) (h : WellFilteredSpace X) :
    WellFilteredSpace Y where
  exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦 U hU hsub := by
    let 𝒦' : Set (Set X) := (fun K : Set Y ↦ e.symm '' K) '' 𝒦
    have h𝒦'ne : 𝒦'.Nonempty := h𝒦ne.image _
    have h𝒦'dir : DirectedOn (· ⊇ ·) 𝒦' := by
      rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
      obtain ⟨K₃, hK₃, h1, h2⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
      exact ⟨e.symm '' K₃, ⟨K₃, hK₃, rfl⟩, image_mono h1, image_mono h2⟩
    have h𝒦'prop : ∀ K' ∈ 𝒦', IsCompact K' ∧ IsSaturated K' := by
      rintro _ ⟨K, hK, rfl⟩
      exact ⟨(h𝒦 K hK).1.image e.symm.continuous,
        (Homeomorph.isSaturated_image_iff e.symm).2 (h𝒦 K hK).2⟩
    have hsub' : ⋂₀ 𝒦' ⊆ e ⁻¹' U := by
      intro x hx
      have hex : e x ∈ ⋂₀ 𝒦 := by
        intro K hK
        obtain ⟨y, hyK, hyx⟩ := hx (e.symm '' K) ⟨K, hK, rfl⟩
        have : e x = y := by
          rw [← hyx]
          exact e.apply_symm_apply y
        exact this ▸ hyK
      exact hsub hex
    obtain ⟨_, ⟨K, hK, rfl⟩, hKU⟩ :=
      h.exists_subset_of_sInter_subset 𝒦' h𝒦'ne h𝒦'dir h𝒦'prop (e ⁻¹' U) (hU.preimage e.continuous)
        hsub'
    refine ⟨K, hK, fun y hy ↦ ?_⟩
    have := hKU ⟨y, hy, rfl⟩
    simpa using this

/-- Being a well-filtered space is invariant under homeomorphism. -/
theorem wellFilteredSpace_iff (e : X ≃ₜ Y) : WellFilteredSpace X ↔ WellFilteredSpace Y :=
  ⟨wellFilteredSpace_of e, wellFilteredSpace_of e.symm⟩

private theorem soberSpace_of (e : X ≃ₜ Y) (h : SoberSpace X) : SoberSpace Y :=
  haveI := h.toQuasiSober
  haveI := h.toT0Space
  { toQuasiSober := e.symm.isClosedEmbedding.quasiSober
    toT0Space := (t0Space_iff e).1 inferInstance }

/-- Being a sober space is invariant under homeomorphism. -/
theorem soberSpace_iff (e : X ≃ₜ Y) : SoberSpace X ↔ SoberSpace Y :=
  ⟨soberSpace_of e, soberSpace_of e.symm⟩

private theorem scottTopologySpace_of (e : X ≃ₜ Y) (h : ScottTopologySpace X) :
    ScottTopologySpace Y where
  isOpen_iff_isScottOpenSpec U := by
    have hopen : IsOpen U ↔ IsOpen (e ⁻¹' U) :=
      ⟨fun hU ↦ hU.preimage e.continuous, fun hU ↦ by
        convert hU.preimage e.symm.continuous
        ext y; simp⟩
    rw [hopen, h.isOpen_iff_isScottOpenSpec]
    constructor
    · rintro ⟨hsat, hdir⟩
      refine ⟨?_, fun D hDne hDdir s hs hsU ↦ ?_⟩
      · have hEq : e '' (e ⁻¹' U) = U := e.surjective.image_preimage U
        rw [← hEq]
        exact (Homeomorph.isSaturated_image_iff e).2 hsat
      · let D' : Set X := e.symm '' D
        have hD'ne : D'.Nonempty := hDne.image e.symm
        have hD'dir : DirectedOn SpecLE D' := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
          exact ⟨e.symm c, ⟨c, hc, rfl⟩, hac.map e.symm.continuous, hbc.map e.symm.continuous⟩
        have hs' : IsSpecLUB D' (e.symm s) :=
          ⟨fun x hx ↦ by
              obtain ⟨d, hd, rfl⟩ := hx
              exact (hs.1 d hd).map e.symm.continuous,
            fun u hu ↦ by
              have : SpecLE s (e u) := hs.2 (e u) fun d hd ↦ by
                have := (hu (e.symm d) ⟨d, hd, rfl⟩).map e.continuous
                simpa using this
              simpa using this.map e.symm.continuous⟩
        obtain ⟨_, ⟨d, hd, rfl⟩, hdU⟩ := hdir D' hD'ne hD'dir (e.symm s) hs' (by simpa using hsU)
        exact ⟨d, hd, by simpa using hdU⟩
    · rintro ⟨hsat, hdir⟩
      refine ⟨?_, fun D hDne hDdir s hs hsU ↦ ?_⟩
      · have hEq : e.symm '' U = e ⁻¹' U := by
          ext x
          simp [e.symm_apply_eq]
        rw [← hEq]
        exact (Homeomorph.isSaturated_image_iff e.symm).2 hsat
      · let D' : Set Y := e '' D
        have hD'ne : D'.Nonempty := hDne.image e
        have hD'dir : DirectedOn SpecLE D' := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
          exact ⟨e c, ⟨c, hc, rfl⟩, hac.map e.continuous, hbc.map e.continuous⟩
        have hs' : IsSpecLUB D' (e s) :=
          ⟨fun y hy ↦ by
              obtain ⟨d, hd, rfl⟩ := hy
              exact (hs.1 d hd).map e.continuous,
            fun u hu ↦ by
              have : SpecLE s (e.symm u) := hs.2 (e.symm u) fun d hd ↦ by
                have := (hu (e d) ⟨d, hd, rfl⟩).map e.symm.continuous
                simpa using this
              simpa using this.map e.continuous⟩
        obtain ⟨_, ⟨d, hd, rfl⟩, hdU⟩ := hdir D' hD'ne hD'dir (e s) hs' hsU
        exact ⟨d, hd, hdU⟩

/-- Having the Scott topology of the specialisation preorder is invariant under homeomorphism. -/
theorem scottTopologySpace_iff (e : X ≃ₜ Y) : ScottTopologySpace X ↔ ScottTopologySpace Y :=
  ⟨scottTopologySpace_of e, scottTopologySpace_of e.symm⟩

private theorem bSpace_of (e : X ≃ₜ Y) (h : BSpace X) : BSpace Y where
  exists_open_saturation U hU y hy := by
    obtain ⟨x, hx, hopen, hmem⟩ :=
      h.exists_open_saturation (e ⁻¹' U) (hU.preimage e.continuous) (e.symm y) (by simpa using hy)
    refine ⟨e x, hx, ?_, ?_⟩
    · have hEq : saturation ({e x} : Set Y) = e '' saturation ({x} : Set X) := by
        rw [← image_singleton, ← Homeomorph.image_saturation e]
      rw [hEq]
      exact e.isOpenMap _ hopen
    · have hEq : saturation ({e x} : Set Y) = e '' saturation ({x} : Set X) := by
        rw [← image_singleton, ← Homeomorph.image_saturation e]
      rw [hEq]
      exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩

/-- Being a $B$-space is invariant under homeomorphism. -/
theorem bSpace_iff (e : X ≃ₜ Y) : BSpace X ↔ BSpace Y :=
  ⟨bSpace_of e, bSpace_of e.symm⟩

private theorem cSpace_of (e : X ≃ₜ Y) (h : CSpace X) : CSpace Y where
  exists_mem_interior_saturation U hU y hy := by
    obtain ⟨x, hx, hmem⟩ :=
      h.exists_mem_interior_saturation (e ⁻¹' U) (hU.preimage e.continuous) (e.symm y)
        (by simpa using hy)
    refine ⟨e x, hx, ?_⟩
    have hEq : saturation ({e x} : Set Y) = e '' saturation ({x} : Set X) := by
      rw [← image_singleton, ← Homeomorph.image_saturation e]
    rw [hEq, ← e.image_interior]
    exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩

/-- Being a $C$-space is invariant under homeomorphism. -/
theorem cSpace_iff (e : X ≃ₜ Y) : CSpace X ↔ CSpace Y :=
  ⟨cSpace_of e, cSpace_of e.symm⟩

private theorem coreCompactSpace_of (e : X ≃ₜ Y) (h : CoreCompactSpace X) :
    CoreCompactSpace Y where
  exists_wayBelowOpen U hU y hy := by
    obtain ⟨V, hV, hVy, hVU, hwb⟩ :=
      h.exists_wayBelowOpen (e ⁻¹' U) (hU.preimage e.continuous) (e.symm y) (by simpa using hy)
    refine ⟨e '' V, e.isOpenMap _ hV, ⟨e.symm y, hVy, e.apply_symm_apply y⟩, ?_, ?_⟩
    · rintro _ ⟨x, hxV, rfl⟩
      exact hVU hxV
    · intro 𝒰 h𝒰 hcov
      let 𝒰' : Set (Set X) := (fun W : Set Y ↦ e ⁻¹' W) '' 𝒰
      have h𝒰' : ∀ W' ∈ 𝒰', IsOpen W' := by
        rintro _ ⟨W, hW, rfl⟩
        exact (h𝒰 W hW).preimage e.continuous
      have hcov' : e ⁻¹' U ⊆ ⋃₀ 𝒰' := by
        intro x hx
        obtain ⟨W, hW, hxW⟩ := mem_sUnion.1 (hcov hx)
        exact mem_sUnion.2 ⟨e ⁻¹' W, ⟨W, hW, rfl⟩, hxW⟩
      obtain ⟨ℱ', hℱ'sub, hℱ'fin, hVcov⟩ := hwb 𝒰' h𝒰' hcov'
      refine ⟨(fun W' : Set X ↦ e '' W') '' ℱ', ?_, hℱ'fin.image _, ?_⟩
      · rintro _ ⟨W', hW', rfl⟩
        obtain ⟨W, hW, rfl⟩ := hℱ'sub hW'
        have hEq : e '' (e ⁻¹' W) = W := e.surjective.image_preimage W
        simpa only [hEq] using hW
      · rintro _ ⟨x, hxV, rfl⟩
        obtain ⟨W', hW', hxW'⟩ := mem_sUnion.1 (hVcov hxV)
        exact mem_sUnion.2 ⟨e '' W', ⟨W', hW', rfl⟩, ⟨x, hxW', rfl⟩⟩

/-- Being a core-compact space is invariant under homeomorphism. -/
theorem coreCompactSpace_iff (e : X ≃ₜ Y) : CoreCompactSpace X ↔ CoreCompactSpace Y :=
  ⟨coreCompactSpace_of e, coreCompactSpace_of e.symm⟩

private theorem prespectralSpace_of (e : X ≃ₜ Y) (h : PrespectralSpace X) : PrespectralSpace Y :=
  haveI := h
  PrespectralSpace.of_isClosedEmbedding e.symm e.symm.isClosedEmbedding

/-- Having a basis of compact open sets (`PrespectralSpace`) is invariant under homeomorphism. -/
theorem prespectralSpace_iff (e : X ≃ₜ Y) : PrespectralSpace X ↔ PrespectralSpace Y :=
  ⟨prespectralSpace_of e, prespectralSpace_of e.symm⟩

private theorem coherentSpace_of (e : X ≃ₜ Y) (h : CoherentSpace X) : CoherentSpace Y where
  isCompact_inter K₁ K₂ hK₁ hS₁ hK₂ hS₂ := by
    have h1 := h.isCompact_inter (e.symm '' K₁) (e.symm '' K₂)
      (hK₁.image e.symm.continuous) ((Homeomorph.isSaturated_image_iff e.symm).2 hS₁)
      (hK₂.image e.symm.continuous) ((Homeomorph.isSaturated_image_iff e.symm).2 hS₂)
    have hEq : e '' ((e.symm '' K₁) ∩ (e.symm '' K₂)) = K₁ ∩ K₂ := by
      ext y
      simp
    rw [← hEq]
    exact h1.image e.continuous

/-- Being a coherent space is invariant under homeomorphism. -/
theorem coherentSpace_iff (e : X ≃ₜ Y) : CoherentSpace X ↔ CoherentSpace Y :=
  ⟨coherentSpace_of e, coherentSpace_of e.symm⟩

private theorem noetherianSpace_of (e : X ≃ₜ Y) (h : TopologicalSpace.NoetherianSpace X) :
    TopologicalSpace.NoetherianSpace Y :=
  haveI := h
  e.symm.isInducing.noetherianSpace

/-- Being a Noetherian space is invariant under homeomorphism. -/
theorem noetherianSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.NoetherianSpace X ↔ TopologicalSpace.NoetherianSpace Y :=
  ⟨noetherianSpace_of e, noetherianSpace_of e.symm⟩

end Homeomorph

end TopologyByExample
