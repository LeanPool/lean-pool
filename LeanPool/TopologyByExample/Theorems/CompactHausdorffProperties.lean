/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import LeanPool.TopologyByExample.Prelude
public import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance

/-!
# Properties for the Compact Hausdorff spaces study

This file defines twelve topological properties central to the structure theory of compact
Hausdorff spaces, together with their invariance under homeomorphism across arbitrary universes:

* `TopologyByExample.CardinalityAtMostContinuum`: `#X ≤ 𝔠` (content id `cardinality-at-most-c`,
  also verified directly as `Cardinal.mk X ≤ Cardinal.continuum`).
* `TopologyByExample.WeightAtMostContinuum`: `X` has a topological basis of cardinality at most `𝔠`.
* `TopologyByExample.CountablyTightSpace`: every closure point lies in the closure of a countable
  subset.
* `TopologyByExample.RadialSpace`: every closure point is the limit of a well-ordered transfinite
  sequence from the set (formulated via well-ordered subsets for universe-polymorphic invariance,
  with `RadialSpace.of_net` converting any well-ordered net in any universe).
* `TopologyByExample.HasNontrivialConvergentSequence`: `X` contains an injective convergent
  sequence.
* `TopologyByExample.ContainsBetaNat`: `X` contains a topological copy of `Ultrafilter ℕ` (`βℕ`).
* `TopologyByExample.HereditarilyParacompactSpace`: every subspace of `X` is paracompact.
* `TopologyByExample.HereditarilySeparableSpace`: every subspace of `X` is separable.
* `TopologyByExample.FSpace`: disjoint cozero sets of continuous real-valued functions have
  disjoint closures.
* `TopologyByExample.DyadicSpace`: `X` is a compact Hausdorff space that is empty or a continuous
  image of a Cantor cube `ι → Bool`.
* `TopologyByExample.EberleinCompactSpace`: `X` is compact Hausdorff and embeds into
  `c₀(Γ) ⊆ (Γ → ℝ)` in the pointwise topology.
* `TopologyByExample.CorsonCompactSpace`: `X` is compact Hausdorff and embeds into the
  Σ-product `Σ(ℝ^Γ) ⊆ (Γ → ℝ)` of countably supported functions.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology Cardinal TopologicalSpace Function

namespace TopologyByExample

universe u v w

/-! ### Definitions -/

/-- The underlying set has cardinality at most the continuum `𝔠`. -/
def CardinalityAtMostContinuum (X : Type u) : Prop := #X ≤ 𝔠

/-- A space has weight at most the continuum if it admits a topological basis of cardinality at
most `𝔠`. -/
class WeightAtMostContinuum (X : Type u) [TopologicalSpace X] : Prop where
  /-- Witness basis of cardinality at most `𝔠`. -/
  out : ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B ≤ 𝔠

/-- A space has countable tightness if every point in the closure of a subset `A` already lies in
the closure of some countable subset of `A`. -/
class CountablyTightSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every closure point lies in the closure of a countable subset. -/
  out : ∀ (A : Set X) (x : X), x ∈ closure A → ∃ C ⊆ A, C.Countable ∧ x ∈ closure C

/-- A space is radial if for every subset `A` and every point `x ∈ closure A`, there is a
well-ordered subset of `A` converging to `x` along `atTop`. See `RadialSpace.of_net` for the
equivalent formulation allowing arbitrary (possibly repeating) well-ordered transfinite sequences
in any universe. -/
class RadialSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every closure point is the limit of a well-ordered subset. -/
  out : ∀ (A : Set X) (x : X), x ∈ closure A →
    ∃ (S : Set X) (_ : Nonempty S) (_ : LinearOrder S) (_ : WellFoundedLT S),
      S ⊆ A ∧ Tendsto (Subtype.val : S → X) atTop (𝓝 x)

/-- A space has a nontrivial convergent sequence if there is an injective sequence `ℕ → X`
converging to some point of `X`. -/
class HasNontrivialConvergentSequence (X : Type u) [TopologicalSpace X] : Prop where
  /-- Witness injective convergent sequence. -/
  out : ∃ (f : ℕ → X) (x : X), Injective f ∧ Tendsto f atTop (𝓝 x)

/-- A space contains a copy of `βℕ` if `Ultrafilter ℕ` embeds topologically into `X`. -/
class ContainsBetaNat (X : Type u) [TopologicalSpace X] : Prop where
  /-- Witness topological embedding of `Ultrafilter ℕ`. -/
  out : ∃ f : Ultrafilter ℕ → X, IsEmbedding f

/-- A space is hereditarily paracompact if every subspace is paracompact. -/
class HereditarilyParacompactSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every subspace is paracompact. -/
  out : ∀ S : Set X, ParacompactSpace S

/-- A space is hereditarily separable if every subspace is separable. -/
class HereditarilySeparableSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every subspace is separable. -/
  out : ∀ S : Set X, SeparableSpace S

/-- A space is an F-space if any two disjoint cozero sets of continuous real-valued functions have
disjoint closures (equivalently, every cozero set is `C*`-embedded). -/
class FSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Disjoint cozero sets have disjoint closures. -/
  out : ∀ (f g : C(X, ℝ)), Disjoint {x | f x ≠ 0} {x | g x ≠ 0} →
    Disjoint (closure {x | f x ≠ 0}) (closure {x | g x ≠ 0})

/-- A space is dyadic if it is compact Hausdorff and either empty or a continuous image of a
Cantor cube `ι → Bool`. -/
class DyadicSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Compactness, Hausdorffness, and continuous surjection from a Cantor cube (when nonempty). -/
  out : CompactSpace X ∧ T2Space X ∧
    (IsEmpty X ∨ ∃ (ι : Type u) (f : (ι → Bool) → X), Continuous f ∧ Surjective f)

/-- A space is Eberlein compact if it is compact Hausdorff and embeds into the space `c₀(Γ)` of
real-valued functions vanishing at infinity (with the topology of pointwise convergence). -/
class EberleinCompactSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Compactness, Hausdorffness, and embedding into `c₀(Γ)`. -/
  out : CompactSpace X ∧ T2Space X ∧
    ∃ (Γ : Type u) (e : X → (Γ → ℝ)), IsEmbedding e ∧
      ∀ (x : X) (ε : ℝ), 0 < ε → {γ : Γ | ε ≤ |e x γ|}.Finite

/-- A space is Corson compact if it is compact Hausdorff and embeds into the Σ-product of lines
`{f : Γ → ℝ | {γ | f γ ≠ 0}.Countable}` with the pointwise topology. -/
class CorsonCompactSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Compactness, Hausdorffness, and embedding into `Σ(ℝ^Γ)`. -/
  out : CompactSpace X ∧ T2Space X ∧
    ∃ (Γ : Type u) (e : X → (Γ → ℝ)), IsEmbedding e ∧
      ∀ x : X, {γ : Γ | e x γ ≠ 0}.Countable

/-! ### Helper for radial spaces from arbitrary well-ordered nets -/

/-- Any well-ordered net `f : I → X` in `A` converging to `x` (with `I` in an arbitrary universe)
can be thinned to a well-ordered subset `S ⊆ A` converging to `x`. -/
theorem exists_wellOrdered_subset_of_net {X : Type u} [TopologicalSpace X] {I : Type w}
    [Nonempty I] [LinearOrder I] [WellFoundedLT I] {A : Set X} {x : X} {f : I → X}
    (hfA : ∀ i, f i ∈ A) (hfx : Tendsto f atTop (𝓝 x)) :
    ∃ (S : Set X) (_ : Nonempty S) (_ : LinearOrder S) (_ : WellFoundedLT S),
      S ⊆ A ∧ Tendsto (Subtype.val : S → X) atTop (𝓝 x) := by
  classical
  by_cases hcof : ∃ a ∈ A, ∀ i : I, ∃ j ≥ i, f j = a
  · rcases hcof with ⟨a, haA, ha⟩
    let S : Set X := {a}
    have : Unique S := ⟨⟨⟨a, rfl⟩⟩, fun s ↦ Subtype.ext s.property⟩
    let : LinearOrder S :=
      { le := fun _ _ ↦ True
        lt := fun _ _ ↦ False
        le_refl := fun _ ↦ trivial
        le_trans := fun _ _ _ _ _ ↦ trivial
        lt_iff_le_not_ge := fun _ _ ↦ by simp
        le_antisymm := fun s t _ _ ↦ Subsingleton.elim s t
        le_total := fun _ _ ↦ Or.inl trivial
        toDecidableLE := fun _ _ ↦ isTrue trivial }
    have : WellFoundedLT S := ⟨fun s ↦ Acc.intro s (fun _ h ↦ False.elim h)⟩
    refine ⟨S, ⟨⟨a, rfl⟩⟩, inferInstance, inferInstance, singleton_subset_iff.2 haA, ?_⟩
    rw [tendsto_nhds]
    intro U hUo hxU
    obtain ⟨i, hi⟩ := mem_atTop_sets.1 ((tendsto_nhds.1 hfx) U hUo hxU)
    obtain ⟨j, hj, hfj⟩ := ha i
    refine mem_atTop_sets.2 ⟨⟨a, rfl⟩, fun s _ ↦ ?_⟩
    have hs : s.val = a := s.property
    change s.val ∈ U
    rw [hs, ← hfj]
    exact hi j hj
  · push Not at hcof
    have hwf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
    have hbd : ∀ a : range f, ({i : I | ∀ j ≥ i, f j ≠ a.val}).Nonempty := fun ⟨a, i, hi⟩ ↦
      hcof a (hi ▸ hfA i)
    let u : range f → I := fun a ↦
      hwf.min {i : I | ∀ j ≥ i, f j ≠ a.val} (hbd a)
    have hu_mem : ∀ (a : range f) (j : I), u a ≤ j → f j ≠ a.val := fun a ↦
      hwf.min_mem {i : I | ∀ j ≥ i, f j ≠ a.val} (hbd a)
    have hu_min : ∀ (a : range f) (i : I), i < u a → ∃ j ≥ i, f j = a.val := by
      intro a i hi
      by_contra h
      push Not at h
      exact hwf.not_lt_min {i : I | ∀ j ≥ i, f j ≠ a.val} h hi
    let J : Set I := range u
    have : Nonempty J := by
      obtain ⟨i₀⟩ := ‹Nonempty I›
      exact ⟨⟨u ⟨f i₀, ⟨i₀, rfl⟩⟩, ⟨_, rfl⟩⟩⟩
    let g : J → range f := fun j ↦ Classical.choose j.property
    have hg_spec : ∀ j : J, u (g j) = j.val := fun j ↦ Classical.choose_spec j.property
    have hg_inj : Injective g := by
      intro j₁ j₂ h
      apply Subtype.ext
      rw [← hg_spec j₁, ← hg_spec j₂, h]
    let g' : J → X := fun j ↦ (g j).val
    have hg'_inj : Injective g' := Subtype.val_injective.comp hg_inj
    let S : Set X := range g'
    let eJS : J ≃ S := Equiv.ofInjective g' hg'_inj
    let : LinearOrder S := eJS.symm.linearOrder
    have : WellFoundedLT S := by
      refine ⟨fun s ↦ ?_⟩
      have hacc : Acc (· < ·) (eJS.symm s) := wellFounded_lt.apply (eJS.symm s)
      have htrans : ∀ j : J, Acc (· < ·) j → Acc (· < ·) (eJS j) := by
        intro j hj
        induction hj with
        | intro j _ ih =>
          refine Acc.intro (eJS j) fun s' hs' ↦ ?_
          have hlt : eJS.symm s' < j := by
            change eJS.symm s' < eJS.symm (eJS j) at hs'
            simpa [Equiv.symm_apply_apply] using hs'
          simpa [Equiv.apply_symm_apply] using ih (eJS.symm s') hlt
      simpa [Equiv.apply_symm_apply] using htrans (eJS.symm s) hacc
    have hSA : S ⊆ A := by
      rintro _ ⟨j, rfl⟩
      rcases (g j).property with ⟨i, hi⟩
      change (g j).val ∈ A
      rw [← hi]
      exact hfA i
    refine ⟨S, ⟨eJS (Classical.arbitrary J)⟩, inferInstance, inferInstance, hSA, ?_⟩
    rw [tendsto_nhds]
    intro U hUo hxU
    obtain ⟨i₀, hi₀⟩ := mem_atTop_sets.1 ((tendsto_nhds.1 hfx) U hUo hxU)
    let j₀ : J := ⟨u ⟨f i₀, ⟨i₀, rfl⟩⟩, ⟨_, rfl⟩⟩
    have hi₀_lt : i₀ < j₀.val := by
      by_contra hle
      exact hu_mem ⟨f i₀, ⟨i₀, rfl⟩⟩ i₀ (le_of_not_gt hle) rfl
    refine mem_atTop_sets.2 ⟨eJS j₀, fun s hs ↦ ?_⟩
    have hle : j₀ ≤ eJS.symm s := by
      change eJS.symm (eJS j₀) ≤ eJS.symm s at hs
      simpa [Equiv.symm_apply_apply] using hs
    have hlt : i₀ < u (g (eJS.symm s)) := by
      rw [hg_spec]
      exact lt_of_lt_of_le hi₀_lt hle
    obtain ⟨k, hk, hfk⟩ := hu_min (g (eJS.symm s)) i₀ hlt
    have hsval : s.val = (g (eJS.symm s)).val := by
      have h1 : eJS (eJS.symm s) = s := eJS.apply_symm_apply s
      exact (congrArg Subtype.val h1).symm
    change s.val ∈ U
    rw [hsval, ← hfk]
    exact hi₀ k hk

/-- Constructor for `RadialSpace` from arbitrary well-ordered nets in any universe. -/
theorem RadialSpace.of_net {X : Type u} [TopologicalSpace X]
    (h : ∀ (A : Set X) (x : X), x ∈ closure A →
      ∃ (I : Type w) (_ : Nonempty I) (_ : LinearOrder I) (_ : WellFoundedLT I) (f : I → X),
        (∀ i, f i ∈ A) ∧ Tendsto f atTop (𝓝 x)) :
    RadialSpace X := ⟨fun A x hx ↦ by
  obtain ⟨I, _, _, _, f, hfA, hfx⟩ := h A x hx
  exact exists_wellOrdered_subset_of_net hfA hfx⟩

/-! ### Homeomorphism invariance across arbitrary universes -/

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Cardinality at most the continuum is invariant under homeomorphism. -/
theorem cardinalityAtMostContinuum_iff (e : X ≃ₜ Y) :
    (#X ≤ 𝔠) ↔ (#Y ≤ 𝔠) := by
  have h := e.toEquiv.lift_cardinal_eq
  have h' : (Cardinal.lift.{v} #X ≤ Cardinal.lift.{v} (𝔠 : Cardinal.{u})) ↔
      (Cardinal.lift.{u} #Y ≤ Cardinal.lift.{u} (𝔠 : Cardinal.{v})) := by
    simp only [Cardinal.lift_continuum]
    rw [h]
  simpa only [Cardinal.lift_le] using h'

namespace Homeomorph

private theorem weightAtMostContinuum_of (e : X ≃ₜ Y) (h : WeightAtMostContinuum X) :
    WeightAtMostContinuum Y := ⟨by
  obtain ⟨B, hB, hcard⟩ := h.out
  refine ⟨(fun s ↦ e '' s) '' B, ?_, ?_⟩
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact e.isOpenMap s (hB.isOpen hs)
    · intro y U hyU hUo
      obtain ⟨s, hsB, hx, hsU⟩ :=
        hB.exists_subset_of_mem_open (show e.symm y ∈ e ⁻¹' U by simpa using hyU)
          (hUo.preimage e.continuous)
      refine ⟨e '' s, ⟨s, hsB, rfl⟩, ⟨e.symm y, hx, e.apply_symm_apply y⟩, ?_⟩
      rintro _ ⟨x, hxs, rfl⟩
      exact hsU hxs
  · have hinj : Injective (fun s : Set X ↦ e '' s) := e.injective.image_injective
    have heq : Cardinal.lift.{u} #((fun s ↦ e '' s) '' B) = Cardinal.lift.{v} #B :=
      (Equiv.Set.imageOfInjOn (fun s ↦ e '' s) B hinj.injOn).symm.lift_cardinal_eq
    have hle : Cardinal.lift.{v} #B ≤ Cardinal.lift.{v} (𝔠 : Cardinal.{u}) :=
      Cardinal.lift_le.2 hcard
    rw [Cardinal.lift_continuum] at hle
    rw [← Cardinal.lift_le.{u}, Cardinal.lift_continuum, heq]
    exact hle⟩

/-- Weight at most the continuum is invariant under homeomorphism. -/
theorem weightAtMostContinuum_iff (e : X ≃ₜ Y) :
    WeightAtMostContinuum X ↔ WeightAtMostContinuum Y :=
  ⟨weightAtMostContinuum_of e, weightAtMostContinuum_of e.symm⟩

private theorem countablyTightSpace_of (e : X ≃ₜ Y) (h : CountablyTightSpace X) :
    CountablyTightSpace Y := ⟨fun A y hy ↦ by
  have hy' : e.symm y ∈ closure (e.symm '' A) := by
    rw [← e.symm.image_closure]
    exact mem_image_of_mem _ hy
  obtain ⟨C, hCA, hCc, hmem⟩ := h.out (e.symm '' A) (e.symm y) hy'
  refine ⟨e '' C, ?_, hCc.image _, ?_⟩
  · rintro _ ⟨x, hxC, rfl⟩
    obtain ⟨a, haA, hxa⟩ := hCA hxC
    simpa [← hxa] using haA
  · rw [← e.image_closure]
    exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩⟩

/-- Countable tightness is invariant under homeomorphism. -/
theorem countablyTightSpace_iff (e : X ≃ₜ Y) :
    CountablyTightSpace X ↔ CountablyTightSpace Y :=
  ⟨countablyTightSpace_of e, countablyTightSpace_of e.symm⟩

private theorem radialSpace_of (e : X ≃ₜ Y) (h : RadialSpace X) : RadialSpace Y := ⟨fun A y hy ↦ by
  have hy' : e.symm y ∈ closure (e.symm '' A) := by
    rw [← e.symm.image_closure]
    exact mem_image_of_mem _ hy
  obtain ⟨S, _, _, _, hSA, htend⟩ := h.out (e.symm '' A) (e.symm y) hy'
  have h1 : ∀ s : S, e s.val ∈ A := by
    intro s
    obtain ⟨a, haA, hsa⟩ := hSA s.property
    simpa [← hsa] using haA
  have h2 : Tendsto (fun s : S ↦ e s.val) atTop (𝓝 y) := by
    have hcomp := (e.continuous.tendsto (e.symm y)).comp htend
    simpa only [Function.comp_def, e.apply_symm_apply] using hcomp
  exact exists_wellOrdered_subset_of_net h1 h2⟩

/-- Radiality is invariant under homeomorphism. -/
theorem radialSpace_iff (e : X ≃ₜ Y) : RadialSpace X ↔ RadialSpace Y :=
  ⟨radialSpace_of e, radialSpace_of e.symm⟩

private theorem hasNontrivialConvergentSequence_of (e : X ≃ₜ Y)
    (h : HasNontrivialConvergentSequence X) : HasNontrivialConvergentSequence Y := ⟨by
  obtain ⟨f, x, hinj, htend⟩ := h.out
  exact ⟨e ∘ f, e x, e.injective.comp hinj, (e.continuous.tendsto x).comp htend⟩⟩

/-- Having a nontrivial convergent sequence is invariant under homeomorphism. -/
theorem hasNontrivialConvergentSequence_iff (e : X ≃ₜ Y) :
    HasNontrivialConvergentSequence X ↔ HasNontrivialConvergentSequence Y :=
  ⟨hasNontrivialConvergentSequence_of e, hasNontrivialConvergentSequence_of e.symm⟩

private theorem containsBetaNat_of (e : X ≃ₜ Y) (h : ContainsBetaNat X) :
    ContainsBetaNat Y := ⟨by
  obtain ⟨f, hf⟩ := h.out
  exact ⟨e ∘ f, e.isEmbedding.comp hf⟩⟩

/-- Containing a copy of `βℕ` is invariant under homeomorphism. -/
theorem containsBetaNat_iff (e : X ≃ₜ Y) : ContainsBetaNat X ↔ ContainsBetaNat Y :=
  ⟨containsBetaNat_of e, containsBetaNat_of e.symm⟩

private theorem hereditarilyParacompactSpace_of (e : X ≃ₜ Y)
    (h : HereditarilyParacompactSpace X) : HereditarilyParacompactSpace Y := ⟨fun T ↦ by
  have := h.out (e.symm '' T)
  have hEq : e '' (e.symm '' T) = T := by
    ext y
    constructor
    · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
      simpa using hy'
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  have he : (e.symm '' T) ≃ₜ T :=
    (e.image (e.symm '' T)).trans (Homeomorph.setCongr hEq)
  exact (paracompactSpace_iff he).1 inferInstance⟩

/-- Hereditary paracompactness is invariant under homeomorphism. -/
theorem hereditarilyParacompactSpace_iff (e : X ≃ₜ Y) :
    HereditarilyParacompactSpace X ↔ HereditarilyParacompactSpace Y :=
  ⟨hereditarilyParacompactSpace_of e, hereditarilyParacompactSpace_of e.symm⟩

private theorem hereditarilySeparableSpace_of (e : X ≃ₜ Y)
    (h : HereditarilySeparableSpace X) : HereditarilySeparableSpace Y := ⟨fun T ↦ by
  have := h.out (e.symm '' T)
  have hEq : e '' (e.symm '' T) = T := by
    ext y
    constructor
    · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
      simpa using hy'
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  have he : (e.symm '' T) ≃ₜ T :=
    (e.image (e.symm '' T)).trans (Homeomorph.setCongr hEq)
  exact (separableSpace_iff he).1 inferInstance⟩

/-- Hereditary separability is invariant under homeomorphism. -/
theorem hereditarilySeparableSpace_iff (e : X ≃ₜ Y) :
    HereditarilySeparableSpace X ↔ HereditarilySeparableSpace Y :=
  ⟨hereditarilySeparableSpace_of e, hereditarilySeparableSpace_of e.symm⟩

private theorem fSpace_of (e : X ≃ₜ Y) (h : FSpace X) : FSpace Y := ⟨fun f g hdisj ↦ by
  let f' : C(X, ℝ) := f.comp e.asContinuousMap
  let g' : C(X, ℝ) := g.comp e.asContinuousMap
  have hf_eq : {x : X | f' x ≠ 0} = e ⁻¹' {y : Y | f y ≠ 0} := rfl
  have hg_eq : {x : X | g' x ≠ 0} = e ⁻¹' {y : Y | g y ≠ 0} := rfl
  have hdisj' : Disjoint {x : X | f' x ≠ 0} {x : X | g' x ≠ 0} := by
    rw [hf_eq, hg_eq]
    exact hdisj.preimage e
  have hcl := h.out f' g' hdisj'
  rw [hf_eq, hg_eq, ← e.preimage_closure, ← e.preimage_closure] at hcl
  rw [disjoint_left] at hcl ⊢
  intro y hyf hyg
  exact hcl (show e.symm y ∈ e ⁻¹' closure {y | f y ≠ 0} by simpa using hyf)
    (show e.symm y ∈ e ⁻¹' closure {y | g y ≠ 0} by simpa using hyg)⟩

/-- Being an F-space is invariant under homeomorphism. -/
theorem fSpace_iff (e : X ≃ₜ Y) : FSpace X ↔ FSpace Y :=
  ⟨fSpace_of e, fSpace_of e.symm⟩

private theorem finset_val_eq_of_equivFin_eq {α : Type w} {β : Type u}
    (F : β → Finset α) (idx : ∀ p : β, (F p) ≃ Fin (F p).card)
    {p₁ p₂ : β} {a₁ a₂ : α} (h1 : a₁ ∈ F p₁) (h2 : a₂ ∈ F p₂)
    (hp : p₁ = p₂) (hn : (idx p₁ ⟨a₁, h1⟩).val = (idx p₂ ⟨a₂, h2⟩).val) : a₁ = a₂ := by
  subst hp
  have hfin : idx p₁ ⟨a₁, h1⟩ = idx p₁ ⟨a₂, h2⟩ := Fin.ext hn
  exact congrArg Subtype.val ((idx p₁).injective hfin)

/-- A continuous surjection from a Cantor cube onto a Hausdorff space factors through a subcube
whose index set injects into `(X × X) × ℕ`. -/
private theorem dyadic_factor_subcube [T2Space X] {ι : Type w} {f : (ι → Bool) → X}
    (hf : Continuous f) (hsurj : Surjective f) :
    ∃ (J : Set ι) (g : (J → Bool) → X),
      Continuous g ∧ Surjective g ∧ ∃ φ : J → (X × X) × ℕ, Injective φ := by
  classical
  have hsep : ∀ p : X × X, p.fst ≠ p.snd →
      ∃ (F : Finset ι) (W : Set (ι → Bool)),
        (∀ a b : ι → Bool, (∀ i ∈ F, a i = b i) → (a ∈ W ↔ b ∈ W)) ∧
        f ⁻¹' {p.fst} ⊆ W ∧ Disjoint W (f ⁻¹' {p.snd}) := by
    intro p hne
    have hK : IsCompact (f ⁻¹' {p.fst}) := (isClosed_singleton.preimage hf).isCompact
    have hU : IsOpen (f ⁻¹' {p.snd}ᶜ) := (isClosed_singleton.preimage hf).isOpen_compl
    have hsub : f ⁻¹' {p.fst} ⊆ f ⁻¹' {p.snd}ᶜ := by
      intro a ha
      change f a ≠ p.snd
      rw [mem_preimage, mem_singleton_iff] at ha
      exact ha.symm ▸ hne
    have hcyl : ∀ a ∈ f ⁻¹' {p.fst}, ∃ F : Finset ι,
        {b : ι → Bool | ∀ i ∈ F, b i = a i} ⊆ f ⁻¹' {p.snd}ᶜ := by
      intro a ha
      have hnhd : f ⁻¹' {p.snd}ᶜ ∈ 𝓝 a := hU.mem_nhds (hsub ha)
      rw [nhds_pi, Filter.mem_pi'] at hnhd
      rcases hnhd with ⟨F, t, ht, hFt⟩
      refine ⟨F, fun b hb ↦ hFt ?_⟩
      intro i hi
      rw [hb i hi]
      exact mem_of_mem_nhds (ht i)
    choose F hF using hcyl
    let C : (a : f ⁻¹' {p.fst}) → Set (ι → Bool) := fun a ↦
      {b : ι → Bool | ∀ i ∈ F a.val a.property, b i = a.val i}
    have hCopen : ∀ a : f ⁻¹' {p.fst}, IsOpen (C a) := by
      intro a
      have hEq : C a = ⋂ i ∈ F a.val a.property, (fun b : ι → Bool ↦ b i) ⁻¹' {a.val i} := by
        ext b; simp [C]
      rw [hEq]
      exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete _).preimage (continuous_apply i)
    have hcov : f ⁻¹' {p.fst} ⊆ ⋃ a : f ⁻¹' {p.fst}, C a := fun a ha ↦
      mem_iUnion.2 ⟨⟨a, ha⟩, fun _ _ ↦ rfl⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover C hCopen hcov
    refine ⟨t.biUnion fun a ↦ F a.val a.property, ⋃ a ∈ t, C a, ?_, ht, ?_⟩
    · intro a b hab
      simp only [mem_iUnion, C, mem_ofPred_eq]
      constructor
      · rintro ⟨c, hc, hac⟩
        refine ⟨c, hc, fun i hi ↦ ?_⟩
        rw [← hab i (Finset.mem_biUnion.2 ⟨c, hc, hi⟩)]
        exact hac i hi
      · rintro ⟨c, hc, hbc⟩
        refine ⟨c, hc, fun i hi ↦ ?_⟩
        rw [hab i (Finset.mem_biUnion.2 ⟨c, hc, hi⟩)]
        exact hbc i hi
    · rw [disjoint_left]
      intro a ha ha2
      simp only [mem_iUnion] at ha
      rcases ha with ⟨c, _, hac⟩
      exact hF c.val c.property hac ha2
  let Fset : X × X → Finset ι := fun p ↦
    if h : p.fst ≠ p.snd then Classical.choose (hsep p h) else ∅
  have hFspec : ∀ p : X × X, (h : p.fst ≠ p.snd) →
      ∃ W : Set (ι → Bool),
        (∀ a b : ι → Bool, (∀ i ∈ Fset p, a i = b i) → (a ∈ W ↔ b ∈ W)) ∧
        f ⁻¹' {p.fst} ⊆ W ∧ Disjoint W (f ⁻¹' {p.snd}) := by
    intro p h
    dsimp only [Fset]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact Classical.choose_spec (hsep p h)
  let J : Set ι := ⋃ p : X × X, (Fset p : Set ι)
  let π : (ι → Bool) → (J → Bool) := fun a j ↦ a j.val
  have hπ_cont : Continuous π := continuous_pi fun j ↦ continuous_apply j.val
  have hπ_surj : Surjective π := fun b ↦
    ⟨fun i ↦ if hi : i ∈ J then b ⟨i, hi⟩ else false, funext fun j ↦ by
      dsimp only [π]
      rw [dite_eq_left_of_eq_true (eq_true j.property)]⟩
  have hfact : ∀ a b : ι → Bool, π a = π b → f a = f b := by
    intro a b hab
    by_contra hne
    obtain ⟨W, hWdep, hWa, hWb⟩ := hFspec (f a, f b) hne
    have haW : a ∈ W := hWa rfl
    have hagree : ∀ i ∈ Fset (f a, f b), a i = b i := by
      intro i hi
      have hiJ : i ∈ J := mem_iUnion.2 ⟨(f a, f b), hi⟩
      exact congrFun hab ⟨i, hiJ⟩
    have hbW : b ∈ W := (hWdep a b hagree).1 haW
    exact (disjoint_left.1 hWb) hbW rfl
  let g : (J → Bool) → X := fun y ↦ f (surjInv hπ_surj y)
  have hgf : ∀ a : ι → Bool, g (π a) = f a := fun a ↦
    hfact (surjInv hπ_surj (π a)) a (surjInv_eq hπ_surj (π a))
  have hg_cont : Continuous g := by
    have hq : IsQuotientMap π :=
      (hπ_cont.isClosedMap).isQuotientMap hπ_cont hπ_surj
    rw [hq.continuous_iff]
    simpa only [Function.comp_def, hgf] using hf
  have hg_surj : Surjective g := by
    intro x
    obtain ⟨a, rfl⟩ := hsurj x
    exact ⟨π a, hgf a⟩
  have hmem : ∀ j : J, ∃ p : X × X, j.val ∈ Fset p := fun j ↦ mem_iUnion.1 j.property
  let idx : ∀ p : X × X, (Fset p) ≃ Fin (Fset p).card := fun p ↦ (Fset p).equivFin
  let φ : J → (X × X) × ℕ := fun j ↦
    let p := Classical.choose (hmem j)
    let hp : j.val ∈ Fset p := Classical.choose_spec (hmem j)
    (p, (idx p ⟨j.val, hp⟩).val)
  have hφ_inj : Injective φ := by
    intro j₁ j₂ h
    exact Subtype.ext <| finset_val_eq_of_equivFin_eq Fset idx
      (Classical.choose_spec (hmem j₁)) (Classical.choose_spec (hmem j₂))
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact ⟨J, g, hg_cont, hg_surj, φ, hφ_inj⟩

private theorem dyadicSpace_of (e : X ≃ₜ Y) (h : DyadicSpace X) : DyadicSpace Y := ⟨by
  rcases h.out with ⟨hK, hT2, hEmpty | ⟨ι, f, hf, hsurj⟩⟩
  · exact ⟨(compactSpace_iff e).1 hK, (t2Space_iff e).1 hT2,
      Or.inl e.symm.isEmpty⟩
  · refine ⟨(compactSpace_iff e).1 hK, (t2Space_iff e).1 hT2, Or.inr ?_⟩
    obtain ⟨J, g, hg_cont, hg_surj, φ, hφ_inj⟩ := dyadic_factor_subcube hf hsurj
    let ψ : (X × X) × ℕ ≃ (Y × Y) × ℕ :=
      (Equiv.prodCongr (Equiv.prodCongr e.toEquiv e.toEquiv) (Equiv.refl ℕ))
    let σ : J → (Y × Y) × ℕ := ψ ∘ φ
    have hσ_inj : Injective σ := ψ.injective.comp hφ_inj
    let J' : Type v := range σ
    let eJ : J' ≃ J := (Equiv.ofInjective σ hσ_inj).symm
    let hCube : (J' → Bool) ≃ₜ (J → Bool) := Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) eJ
    refine ⟨J', e ∘ g ∘ hCube, e.continuous.comp (hg_cont.comp hCube.continuous),
      e.surjective.comp (hg_surj.comp hCube.surjective)⟩⟩

/-- Being a dyadic space is invariant under homeomorphism. -/
theorem dyadicSpace_iff (e : X ≃ₜ Y) : DyadicSpace X ↔ DyadicSpace Y :=
  ⟨dyadicSpace_of e, dyadicSpace_of e.symm⟩

private theorem subtype_val_eq_of_inj_eq {α : Type w} {β : Type u}
    (P : β → α → Prop) (ι : ∀ x : β, {a : α // P x a} → ℕ)
    (hι : ∀ x, Injective (ι x))
    {x₁ x₂ : β} {a₁ a₂ : α} (h1 : P x₁ a₁) (h2 : P x₂ a₂)
    (hx : x₁ = x₂) (hn : ι x₁ ⟨a₁, h1⟩ = ι x₂ ⟨a₂, h2⟩) : a₁ = a₂ := by
  subst hx
  exact congrArg Subtype.val (hι x₁ hn)

/-- Restricting a countably-supported embedding `X → (Γ → ℝ)` to the active coordinates gives an
embedding whose index set injects into `X × ℕ`. -/
private theorem restrict_countable_support {Γ : Type w} {f : X → (Γ → ℝ)}
    (hf : IsEmbedding f) (hsupp : ∀ x : X, {γ : Γ | f x γ ≠ 0}.Countable) :
    ∃ (Γ' : Set Γ),
      IsEmbedding (fun (x : X) (γ : Γ') ↦ f x γ.val) ∧
      (∀ (x : X) (γ : Γ), γ ∉ Γ' → f x γ = 0) ∧
      ∃ φ : Γ' → X × ℕ, Injective φ := by
  classical
  let Γ' : Set Γ := {γ : Γ | ∃ x : X, f x γ ≠ 0}
  have hzero : ∀ (x : X) (γ : Γ), γ ∉ Γ' → f x γ = 0 := by
    intro x γ hγ
    by_contra hne
    exact hγ ⟨x, hne⟩
  let g : X → (Γ' → ℝ) := fun x γ ↦ f x γ.val
  let extMap : (Γ' → ℝ) → (Γ → ℝ) := fun u γ ↦ if h : γ ∈ Γ' then u ⟨γ, h⟩ else 0
  have hext_cont : Continuous extMap := by
    refine continuous_pi fun γ ↦ ?_
    by_cases hγ : γ ∈ Γ'
    · simpa [extMap, hγ] using
        (continuous_apply (⟨γ, hγ⟩ : Γ') : Continuous fun u : Γ' → ℝ ↦ u ⟨γ, hγ⟩)
    · simpa [extMap, hγ] using (continuous_const : Continuous fun _ : Γ' → ℝ ↦ (0 : ℝ))
  have hcomp : extMap ∘ g = f := by
    funext x γ
    by_cases hγ : γ ∈ Γ'
    · simp [extMap, g, hγ]
    · simp [extMap, hγ, hzero x γ hγ]
  have hg_cont : Continuous g :=
    continuous_pi fun γ ↦ (continuous_apply γ.val).comp hf.continuous
  have hg_ind : IsInducing g := by
    refine .of_comp hg_cont hext_cont ?_
    rw [hcomp]
    exact hf.isInducing
  have hg_inj : Injective g := by
    intro x₁ x₂ h
    apply hf.injective
    have := congrArg extMap h
    simpa only [← Function.comp_apply (f := extMap), hcomp] using this
  have hcount : ∀ x : X, ∃ ι : {γ : Γ | f x γ ≠ 0} → ℕ, Injective ι := by
    intro x
    have : Countable {γ : Γ | f x γ ≠ 0} := (hsupp x).to_subtype
    exact exists_injective_nat _
  choose ι hι using hcount
  let φ : Γ' → X × ℕ := fun γ ↦
    let x := Classical.choose γ.property
    let hx : f x γ.val ≠ 0 := Classical.choose_spec γ.property
    (x, ι x ⟨γ.val, hx⟩)
  have hφ_inj : Injective φ := by
    intro γ₁ γ₂ h
    exact Subtype.ext <| subtype_val_eq_of_inj_eq (fun x γ ↦ f x γ ≠ 0) ι hι
      (Classical.choose_spec γ₁.property) (Classical.choose_spec γ₂.property)
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact ⟨Γ', ⟨hg_ind, hg_inj⟩, hzero, φ, hφ_inj⟩

private theorem eberleinCompactSpace_of (e : X ≃ₜ Y) (h : EberleinCompactSpace X) :
    EberleinCompactSpace Y := ⟨by
  rcases h.out with ⟨hK, hT2, Γ, f, hf, hc0⟩
  have hsupp : ∀ x : X, {γ : Γ | f x γ ≠ 0}.Countable := by
    intro x
    have hsub : {γ : Γ | f x γ ≠ 0} ⊆ ⋃ n : ℕ, {γ : Γ | (1 / ((n : ℝ) + 1)) ≤ |f x γ|} := by
      intro γ hγ
      have hpos : 0 < |f x γ| := abs_pos.2 hγ
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact mem_iUnion.2 ⟨n, le_of_lt hn⟩
    have hU : (⋃ n : ℕ, {γ : Γ | (1 / ((n : ℝ) + 1)) ≤ |f x γ|}).Countable :=
      Set.countable_iUnion fun n : ℕ ↦
        (hc0 x (1 / ((n : ℝ) + 1)) (one_div_pos.2 (Nat.cast_add_one_pos n))).countable
    exact hU.mono hsub
  obtain ⟨Γ', hg, _, φ, hφ_inj⟩ := restrict_countable_support hf hsupp
  let ψ : X × ℕ ≃ Y × ℕ := Equiv.prodCongr e.toEquiv (Equiv.refl ℕ)
  let σ : Γ' → Y × ℕ := ψ ∘ φ
  have hσ_inj : Injective σ := ψ.injective.comp hφ_inj
  let Γ'' : Type v := range σ
  let eΓ : Γ'' ≃ Γ' := (Equiv.ofInjective σ hσ_inj).symm
  let hPi : (Γ' → ℝ) ≃ₜ (Γ'' → ℝ) := Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) eΓ.symm
  refine ⟨(compactSpace_iff e).1 hK, (t2Space_iff e).1 hT2, Γ'',
    fun y γ ↦ f (e.symm y) (eΓ γ).val, ?_, ?_⟩
  · have hEq : (fun (y : Y) (γ : Γ'') ↦ f (e.symm y) (eΓ γ).val) =
        hPi ∘ (fun (x : X) (γ : Γ') ↦ f x γ.val) ∘ e.symm := by
      funext y γ
      simp [hPi, Homeomorph.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
    rw [hEq]
    exact hPi.isEmbedding.comp (hg.comp e.symm.isEmbedding)
  · intro y ε hε
    have hfin : {γ : Γ | ε ≤ |f (e.symm y) γ|}.Finite := hc0 (e.symm y) ε hε
    have hinj : Injective (fun γ : Γ'' ↦ (eΓ γ).val) := Subtype.val_injective.comp eΓ.injective
    exact hfin.preimage hinj.injOn⟩

/-- Being an Eberlein compact space is invariant under homeomorphism. -/
theorem eberleinCompactSpace_iff (e : X ≃ₜ Y) :
    EberleinCompactSpace X ↔ EberleinCompactSpace Y :=
  ⟨eberleinCompactSpace_of e, eberleinCompactSpace_of e.symm⟩

private theorem corsonCompactSpace_of (e : X ≃ₜ Y) (h : CorsonCompactSpace X) :
    CorsonCompactSpace Y := ⟨by
  rcases h.out with ⟨hK, hT2, Γ, f, hf, hsupp⟩
  obtain ⟨Γ', hg, _, φ, hφ_inj⟩ := restrict_countable_support hf hsupp
  let ψ : X × ℕ ≃ Y × ℕ := Equiv.prodCongr e.toEquiv (Equiv.refl ℕ)
  let σ : Γ' → Y × ℕ := ψ ∘ φ
  have hσ_inj : Injective σ := ψ.injective.comp hφ_inj
  let Γ'' : Type v := range σ
  let eΓ : Γ'' ≃ Γ' := (Equiv.ofInjective σ hσ_inj).symm
  let hPi : (Γ' → ℝ) ≃ₜ (Γ'' → ℝ) := Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) eΓ.symm
  refine ⟨(compactSpace_iff e).1 hK, (t2Space_iff e).1 hT2, Γ'',
    fun y γ ↦ f (e.symm y) (eΓ γ).val, ?_, ?_⟩
  · have hEq : (fun (y : Y) (γ : Γ'') ↦ f (e.symm y) (eΓ γ).val) =
        hPi ∘ (fun (x : X) (γ : Γ') ↦ f x γ.val) ∘ e.symm := by
      funext y γ
      simp [hPi, Homeomorph.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
    rw [hEq]
    exact hPi.isEmbedding.comp (hg.comp e.symm.isEmbedding)
  · intro y
    have hcnt : {γ : Γ | f (e.symm y) γ ≠ 0}.Countable := hsupp (e.symm y)
    have hinj : Injective (fun γ : Γ'' ↦ (eΓ γ).val) := Subtype.val_injective.comp eΓ.injective
    exact hcnt.preimage hinj⟩

/-- Being a Corson compact space is invariant under homeomorphism. -/
theorem corsonCompactSpace_iff (e : X ≃ₜ Y) :
    CorsonCompactSpace X ↔ CorsonCompactSpace Y :=
  ⟨corsonCompactSpace_of e, corsonCompactSpace_of e.symm⟩

end Homeomorph

end TopologyByExample
