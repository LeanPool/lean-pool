/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.Wedge
public import LeanPool.TopologyByExample.Spaces.Circle
import LeanPool.TopologyByExample.Theorems.ArcPathTools
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Single-point indiscrete blow-up, tail blow-up, and loop blow-up

Given a topological space `X` and a point `p : X`, `PointBlowUp X p` duplicates `p` into an
indiscrete pair `{dup, of p}` carrying the topology induced by the retraction `retract` sending
both copies to `p` and every other `of x` to `x`. Because every open and closed set is saturated
with respect to `retract`, `PointBlowUp X p` destroys `T₀` while preserving and reflecting
regularity, complete regularity, normality, complete normality, perfect normality, connectedness,
path connectedness, local connectedness, local path connectedness, strong connectedness,
ultraconnectedness, hyperconnectedness, and countable metacompactness.

Combining `PointBlowUp` with a closed-point wedge yields two universal non-`T₀` operators on
spaces with a closed point (`HasClosedPoint X`):
* `IndiscreteTailBlowUp X`: wedges `X` at its canonical closed point with the unit interval
  `[0, 1]` at `1`, then blows up the free endpoint `0`. This destroys `T₀`, arc connectedness, and
  local arc connectedness while preserving and reflecting all separation axioms from regularity
  through perfect normality, connectedness, path connectedness, local connectedness, local path
  connectedness, and countable metacompactness.
* `IndiscreteLoopBlowUp X`: wedges `X` at its canonical closed point with the circle `S¹` at `1`,
  then blows up the antipodal point `-1`. This destroys `T₀` and local arc connectedness while
  preserving and reflecting arc connectedness (via paths bypassing `-1` along the two arcs of the
  circle), regularity through perfect normality, connectedness, path connectedness, local
  connectedness, local path connectedness, and countable metacompactness.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped unitInterval Real

universe u

namespace TopologyByExample

/-! ### Generic single-point indiscrete blow-up -/

/-- The single-point indiscrete blow-up of `X` at `p : X`, adding a duplicate `dup` inseparable
from `of p`. -/
inductive PointBlowUp (X : Type u) (p : X) : Type u
  | dup : PointBlowUp X p
  | of (x : X) : PointBlowUp X p

namespace PointBlowUp

variable {X : Type u} {p : X}

/-- Retraction collapsing the indiscrete pair `{dup, of p}` back to `p`. -/
def retract : PointBlowUp X p → X
  | dup => p
  | of x => x

@[simp] theorem retract_dup : retract (X := X) (p := p) dup = p := rfl
@[simp] theorem retract_of (x : X) : retract (X := X) (p := p) (of x) = x := rfl

/-- `retract` is surjective. -/
theorem retract_surjective : Function.Surjective (retract (X := X) (p := p)) :=
  fun x ↦ ⟨of x, rfl⟩

/-- `of` is injective. -/
theorem of_injective : Function.Injective (of (X := X) (p := p)) :=
  fun _ _ h ↦ of.inj h

/-- If `retract z ≠ p`, then `z = of (retract z)`. -/
theorem eq_of_of_retract_ne {z : PointBlowUp X p} (hz : retract z ≠ p) :
    z = of (retract z) := by
  cases z with
  | dup => exact False.elim (hz rfl)
  | of x => rfl

/-- `PointBlowUp X p` is always nonempty. -/
instance : Nonempty (PointBlowUp X p) := ⟨dup⟩

/-- `PointBlowUp X p` is always nontrivial. -/
instance : Nontrivial (PointBlowUp X p) := ⟨⟨dup, of p, fun h ↦ by cases h⟩⟩

variable [TopologicalSpace X]

/-- Topology on `PointBlowUp X p`, induced by `retract : PointBlowUp X p → X`. -/
instance : TopologicalSpace (PointBlowUp X p) :=
  TopologicalSpace.induced (retract (p := p)) inferInstance

/-- `retract` is an inducing map. -/
theorem isInducing_retract : IsInducing (retract (X := X) (p := p)) := ⟨rfl⟩

/-- `retract` is continuous. -/
theorem continuous_retract : Continuous (retract (X := X) (p := p)) :=
  isInducing_retract.continuous

/-- A map into `PointBlowUp X p` is continuous iff its composition with `retract` is. -/
theorem continuous_iff_retract {Z : Type*} [TopologicalSpace Z] {f : Z → PointBlowUp X p} :
    Continuous f ↔ Continuous (retract ∘ f) :=
  continuous_induced_rng

/-- `of : X → PointBlowUp X p` is an embedding. -/
theorem isEmbedding_of : IsEmbedding (of (X := X) (p := p)) := by
  refine ⟨⟨?_⟩, of_injective⟩
  change _ = TopologicalSpace.induced of (TopologicalSpace.induced retract _)
  rw [induced_compose]
  exact induced_id.symm

/-- `of : X → PointBlowUp X p` is continuous. -/
theorem continuous_of : Continuous (of (X := X) (p := p)) := isEmbedding_of.continuous

/-- Every open set in `PointBlowUp X p` is saturated (`retract ⁻¹' (of ⁻¹' U) = U`). -/
theorem preimage_retract_of_isOpen {U : Set (PointBlowUp X p)} (hU : IsOpen U) :
    retract ⁻¹' (of ⁻¹' U) = U := by
  obtain ⟨V, _, rfl⟩ := isOpen_induced_iff.mp hU
  ext z
  cases z <;> rfl

/-- Every closed set in `PointBlowUp X p` is saturated. -/
theorem preimage_retract_of_isClosed {F : Set (PointBlowUp X p)} (hF : IsClosed F) :
    retract ⁻¹' (of ⁻¹' F) = F := by
  rw [← compl_inj_iff, ← preimage_compl, ← preimage_compl]
  exact preimage_retract_of_isOpen hF.isOpen_compl

/-- `dup` and `of p` are topologically inseparable. -/
theorem inseparable_dup_of : Inseparable (dup : PointBlowUp X p) (of p) := by
  rw [← isInducing_retract.inseparable_iff]
  rfl

/-- `PointBlowUp X p` is never `T₀`. -/
theorem not_t0Space : ¬T0Space (PointBlowUp X p) := fun _ ↦ by
  have h : (dup : PointBlowUp X p) = of p := inseparable_dup_of.eq
  cases h

/-- If `{q}` is closed in `X` and `q ≠ p`, then `{of q}` is closed in `PointBlowUp X p`. -/
theorem isClosed_singleton_of {q : X} (hq : IsClosed ({q} : Set X)) (hqp : q ≠ p) :
    IsClosed ({of q} : Set (PointBlowUp X p)) := by
  have hEq : ({of q} : Set (PointBlowUp X p)) = retract ⁻¹' {q} := by
    ext z
    cases z with
    | dup => exact ⟨fun h ↦ (by cases h), fun h ↦ False.elim (hqp h.symm)⟩
    | of x => simp [retract]
  rw [hEq]
  exact hq.preimage continuous_retract

/-- Regularity is preserved and reflected by `PointBlowUp`. -/
theorem regularSpace_iff : RegularSpace (PointBlowUp X p) ↔ RegularSpace X :=
  ⟨fun _ ↦ (isEmbedding_of (p := p)).isInducing.regularSpace,
   fun _ ↦ (isInducing_retract (p := p)).regularSpace⟩

/-- Complete regularity is preserved and reflected by `PointBlowUp`. -/
theorem completelyRegularSpace_iff :
    CompletelyRegularSpace (PointBlowUp X p) ↔ CompletelyRegularSpace X :=
  ⟨fun _ ↦ (isEmbedding_of (p := p)).isInducing.completelyRegularSpace,
   fun _ ↦ (isInducing_retract (p := p)).completelyRegularSpace⟩

/-- Normality is preserved and reflected by `PointBlowUp`. -/
theorem normalSpace_iff : NormalSpace (PointBlowUp X p) ↔ NormalSpace X := by
  constructor
  · intro _
    refine ⟨fun A B hA hB hAB ↦ ?_⟩
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation
      (hA.preimage (continuous_retract (p := p))) (hB.preimage continuous_retract)
      (hAB.preimage retract)
    refine ⟨of ⁻¹' U, of ⁻¹' V, hU.preimage continuous_of, hV.preimage continuous_of,
      fun x hx ↦ hAU hx, fun x hx ↦ hBV hx, hUV.preimage of⟩
  · intro _
    refine ⟨fun A B hA hB hAB ↦ ?_⟩
    have hA' : IsClosed (of ⁻¹' A) := hA.preimage continuous_of
    have hB' : IsClosed (of ⁻¹' B) := hB.preimage continuous_of
    have hdis : Disjoint (of ⁻¹' A) (of ⁻¹' B) := hAB.preimage of
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA' hB' hdis
    refine ⟨retract ⁻¹' U, retract ⁻¹' V,
      hU.preimage continuous_retract, hV.preimage continuous_retract, ?_, ?_, hUV.preimage retract⟩
    · rw [← preimage_retract_of_isClosed hA]; exact preimage_mono hAU
    · rw [← preimage_retract_of_isClosed hB]; exact preimage_mono hBV

/-- Complete normality is preserved and reflected by `PointBlowUp`. -/
theorem completelyNormalSpace_iff :
    CompletelyNormalSpace (PointBlowUp X p) ↔ CompletelyNormalSpace X :=
  ⟨fun _ ↦ (isEmbedding_of (p := p)).isInducing.completelyNormalSpace,
   fun _ ↦ (isInducing_retract (p := p)).completelyNormalSpace⟩

/-- Perfect normality is preserved and reflected by `PointBlowUp`. -/
theorem perfectlyNormalSpace_iff :
    PerfectlyNormalSpace (PointBlowUp X p) ↔ PerfectlyNormalSpace X :=
  ⟨fun _ ↦ (isEmbedding_of (p := p)).isInducing.perfectlyNormalSpace,
   fun _ ↦ (isInducing_retract (p := p)).perfectlyNormalSpace⟩

/-- A preimage `retract ⁻¹' s` is preconnected whenever `s` is preconnected. -/
theorem isPreconnected_preimage_retract {s : Set X} (hs : IsPreconnected s) :
    IsPreconnected (retract (p := p) ⁻¹' s) := by
  intro U V hU hV hsub ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
  have h1 : s ⊆ of ⁻¹' U ∪ of ⁻¹' V := fun x hx ↦ hsub (show retract (of x) ∈ s from hx)
  obtain ⟨x, hxs, hxU, hxV⟩ := hs _ _ (hU.preimage continuous_of) (hV.preimage continuous_of) h1
    ⟨retract a, ha, by rwa [← preimage_retract_of_isOpen hU] at haU⟩
    ⟨retract b, hb, by rwa [← preimage_retract_of_isOpen hV] at hbV⟩
  exact ⟨of x, hxs, hxU, hxV⟩

/-- Connectedness is preserved and reflected by `PointBlowUp`. -/
theorem preconnectedSpace_iff : PreconnectedSpace (PointBlowUp X p) ↔ PreconnectedSpace X := by
  constructor
  · intro _
    exact ⟨by simpa [retract_surjective.range_eq] using
      isPreconnected_range (continuous_retract (p := p))⟩
  · intro _
    exact ⟨by simpa only [preimage_univ] using
      isPreconnected_preimage_retract (p := p) (isPreconnected_univ (α := X))⟩

/-- Any path in `X` lifts to a path in `PointBlowUp X p` between arbitrary preimages of its
endpoints. -/
theorem joinedIn_preimage_retract {s : Set X} {a b : PointBlowUp X p}
    (h : JoinedIn s (retract a) (retract b)) :
    JoinedIn (retract (p := p) ⁻¹' s) a b := by
  classical
  obtain ⟨γ, hγ⟩ := h
  refine ⟨⟨⟨fun t ↦ if t = 0 then a else if t = 1 then b else of (γ t), ?_⟩,
    by simp, by simp⟩, fun t ↦ ?_⟩
  · rw [continuous_iff_retract]
    convert γ.continuous using 1
    ext t
    by_cases h0 : t = 0
    · subst h0; simp [γ.source]
    · by_cases h1 : t = 1
      · subst h1; simp [h0, γ.target]
      · simp [h0, h1]
  · change retract (if t = 0 then a else if t = 1 then b else of (γ t)) ∈ s
    split_ifs with h0 h1
    · subst h0; simpa [γ.source] using hγ 0
    · subst h1; simpa [γ.target] using hγ 1
    · exact hγ t

/-- Path connectedness is preserved and reflected by `PointBlowUp`. -/
theorem pathPreconnectedSpace_iff :
    PathPreconnectedSpace (PointBlowUp X p) ↔ PathPreconnectedSpace X := by
  constructor
  · intro _
    exact ⟨fun a b ↦ (PathPreconnectedSpace.joined (of (p := p) a) (of b)).map continuous_retract⟩
  · intro _
    refine ⟨fun a b ↦ ?_⟩
    have h := joinedIn_preimage_retract (s := univ) (a := a) (b := b)
      (joinedIn_univ.mpr (PathPreconnectedSpace.joined (retract a) (retract b)))
    exact joinedIn_univ.mp (by simpa only [preimage_univ] using h)

/-- Local connectedness is preserved and reflected by `PointBlowUp`. -/
theorem locallyConnectedSpace_iff :
    LocallyConnectedSpace (PointBlowUp X p) ↔ LocallyConnectedSpace X := by
  constructor
  · intro hLC
    rw [locallyConnectedSpace_iff_connected_subsets]
    intro x U hU
    obtain ⟨V, hVn, hVc, hVU⟩ := locallyConnectedSpace_iff_connected_subsets.mp hLC
      (of x) (retract ⁻¹' U) (continuous_retract.continuousAt.preimage_mem_nhds hU)
    obtain ⟨O, hOV, hOo, hxO⟩ := mem_nhds_iff.mp hVn
    refine ⟨retract '' V,
      mem_of_superset ((hOo.preimage continuous_of).mem_nhds hxO) fun u hu ↦
        ⟨of u, hOV hu, rfl⟩,
      hVc.image _ continuous_retract.continuousOn, image_subset_iff.mpr hVU⟩
  · intro hLC
    rw [locallyConnectedSpace_iff_connected_subsets]
    intro z W hW
    obtain ⟨O, hOW, hOo, hzO⟩ := mem_nhds_iff.mp hW
    obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hOo
    obtain ⟨V, hVn, hVc, hVU⟩ := locallyConnectedSpace_iff_connected_subsets.mp hLC
      (retract z) U (hUo.mem_nhds hzO)
    exact ⟨retract ⁻¹' V, continuous_retract.continuousAt.preimage_mem_nhds hVn,
      isPreconnected_preimage_retract hVc, (preimage_mono hVU).trans hOW⟩

/-- Local path connectedness is preserved and reflected by `PointBlowUp`. -/
theorem locallyPathConnectedSpace_iff :
    LocallyPathConnectedSpace (PointBlowUp X p) ↔ LocallyPathConnectedSpace X := by
  constructor
  · intro _
    constructor; intro x; rw [hasBasis_self]; intro U hU
    obtain ⟨V, hVn, hVpc, hVU⟩ := (hasBasis_self.mp
      (LocallyPathConnectedSpace.path_connected_basis (of (p := p) x)))
      (retract ⁻¹' U) (continuous_retract.continuousAt.preimage_mem_nhds hU)
    obtain ⟨O, hOV, hOo, hxO⟩ := mem_nhds_iff.mp hVn
    exact ⟨retract '' V,
      mem_of_superset ((hOo.preimage continuous_of).mem_nhds hxO) fun u hu ↦
        ⟨of u, hOV hu, rfl⟩,
      hVpc.image continuous_retract, image_subset_iff.mpr hVU⟩
  · intro _
    constructor; intro z; rw [hasBasis_self]; intro W hW
    obtain ⟨O, hOW, hOo, hzO⟩ := mem_nhds_iff.mp hW
    obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hOo
    obtain ⟨V, hVn, hVpc, hVU⟩ := (hasBasis_self.mp
      (LocallyPathConnectedSpace.path_connected_basis (retract z))) U (hUo.mem_nhds hzO)
    refine ⟨retract ⁻¹' V, continuous_retract.continuousAt.preimage_mem_nhds hVn,
      ⟨z, show retract z ∈ V from mem_of_mem_nhds hVn, fun w hw ↦
        joinedIn_preimage_retract (hVpc.joinedIn (retract z) (mem_of_mem_nhds hVn) (retract w) hw)⟩,
      (preimage_mono hVU).trans hOW⟩

/-- Strong connectedness is preserved and reflected by `PointBlowUp`. -/
theorem stronglyConnectedSpace_iff :
    StronglyConnectedSpace (PointBlowUp X p) ↔ StronglyConnectedSpace X := by
  constructor
  · intro _
    refine ⟨fun f a b ↦ StronglyConnectedSpace.apply_eq_apply
      ⟨f ∘ retract, f.continuous.comp continuous_retract⟩ (of (p := p) a) (of b)⟩
  · intro _
    refine ⟨fun f a b ↦ ?_⟩
    have hfactor : ∀ z : PointBlowUp X p, f z = f (of (retract z)) := by
      intro z
      cases z with
      | dup => exact (inseparable_dup_of.map f.continuous).eq
      | of x => rfl
    rw [hfactor a, hfactor b]
    exact StronglyConnectedSpace.apply_eq_apply
      ⟨f ∘ of, f.continuous.comp continuous_of⟩ (retract a) (retract b)

/-- Countable metacompactness is preserved and reflected by `PointBlowUp`. -/
theorem countablyMetacompactSpace_iff :
    CountablyMetacompactSpace (PointBlowUp X p) ↔ CountablyMetacompactSpace X := by
  constructor
  · intro _
    refine ⟨fun U hUc hUo hUcov ↦ ?_⟩
    let U' : Set (Set (PointBlowUp X p)) := (fun u ↦ retract (p := p) ⁻¹' u) '' U
    have hcov : ⋃₀ U' = univ := by
      refine eq_univ_of_forall fun z ↦ ?_
      obtain ⟨u, hu, hzu⟩ := mem_sUnion.mp (hUcov.symm ▸ trivial : retract z ∈ ⋃₀ U)
      exact mem_sUnion.mpr ⟨retract ⁻¹' u, mem_image_of_mem _ hu, hzu⟩
    obtain ⟨V, hVo, hVcov, hVpf, hVref⟩ := CountablyMetacompactSpace.pointFinite_refinement
      U' (hUc.image _) (by rintro _ ⟨u, hu, rfl⟩; exact (hUo u hu).preimage continuous_retract) hcov
    refine ⟨(fun v ↦ of ⁻¹' v) '' V, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩; exact (hVo v hv).preimage continuous_of
    · refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨v, hv, hxv⟩ := mem_sUnion.mp (hVcov.symm ▸ trivial : of (p := p) x ∈ ⋃₀ V)
      exact mem_sUnion.mpr ⟨of ⁻¹' v, mem_image_of_mem _ hv, hxv⟩
    · intro x
      have hfin : {v : V | of x ∈ (v : Set (PointBlowUp X p))}.Finite := hVpf (of x)
      refine (hfin.image (fun v : V ↦ (⟨of ⁻¹' v.val, mem_image_of_mem _ v.property⟩ :
        ((fun v ↦ of ⁻¹' v) '' V)))).subset ?_
      rintro ⟨_, ⟨v, hv, rfl⟩⟩ hx
      exact ⟨⟨v, hv⟩, hx, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVref v hv
      exact ⟨u, hu, preimage_mono hvu⟩
  · intro _
    refine ⟨fun U hUc hUo hUcov ↦ ?_⟩
    let U' : Set (Set X) := (fun u ↦ of (p := p) ⁻¹' u) '' U
    have hcov : ⋃₀ U' = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp (hUcov.symm ▸ trivial : of (p := p) x ∈ ⋃₀ U)
      exact mem_sUnion.mpr ⟨of ⁻¹' u, mem_image_of_mem _ hu, hxu⟩
    obtain ⟨V, hVo, hVcov, hVpf, hVref⟩ := CountablyMetacompactSpace.pointFinite_refinement
      U' (hUc.image _) (by rintro _ ⟨u, hu, rfl⟩; exact (hUo u hu).preimage continuous_of) hcov
    refine ⟨(fun v ↦ retract ⁻¹' v) '' V, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩; exact (hVo v hv).preimage continuous_retract
    · refine eq_univ_of_forall fun z ↦ ?_
      obtain ⟨v, hv, hzv⟩ := mem_sUnion.mp (hVcov.symm ▸ trivial : retract z ∈ ⋃₀ V)
      exact mem_sUnion.mpr ⟨retract ⁻¹' v, mem_image_of_mem _ hv, hzv⟩
    · intro z
      have hfin : {v : V | retract z ∈ (v : Set X)}.Finite := hVpf (retract z)
      refine (hfin.image (fun v : V ↦ (⟨retract ⁻¹' v.val, mem_image_of_mem _ v.property⟩ :
        ((fun v ↦ retract ⁻¹' v) '' V)))).subset ?_
      rintro ⟨_, ⟨v, hv, rfl⟩⟩ hz
      exact ⟨⟨v, hv⟩, hz, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVref v hv
      refine ⟨u, hu, ?_⟩
      rw [← preimage_retract_of_isOpen (hUo u hu)]
      exact preimage_mono hvu

end PointBlowUp

/-! ### Indiscrete tail blow-up -/

/-- The indiscrete tail blow-up of `X`: when `X` has a closed point, wedges `X` at its canonical
closed point with `[0, 1]` at `1` and blows up the free endpoint `0` into an indiscrete pair;
otherwise a degenerate singleton. -/
inductive IndiscreteTailBlowUp (X : Type u) [TopologicalSpace X] : Type u
  | ofBlowUp (h : HasClosedPoint X)
      (z : PointBlowUp (WedgeAt X unitInterval (ClosedPointWedge.canonicalBasepoint h) 1)
        (WedgeAt.inr (0 : unitInterval))) : IndiscreteTailBlowUp X
  | fallback (h : ¬HasClosedPoint X) : IndiscreteTailBlowUp X

namespace IndiscreteTailBlowUp

variable {X : Type u} [TopologicalSpace X]

/-- Topology on `IndiscreteTailBlowUp X`. -/
instance : TopologicalSpace (IndiscreteTailBlowUp X) where
  IsOpen s := ∀ h : HasClosedPoint X, IsOpen (ofBlowUp h ⁻¹' s)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ hs ht h := (hs h).inter (ht h)
  isOpen_sUnion S hS h := by
    rw [preimage_sUnion]
    exact isOpen_biUnion fun s hs ↦ hS s hs h

/-- `IndiscreteTailBlowUp X` is always nonempty. -/
instance : Nonempty (IndiscreteTailBlowUp X) := by
  by_cases h : HasClosedPoint X
  · exact ⟨ofBlowUp h .dup⟩
  · exact ⟨fallback h⟩

/-- Homeomorphism identifying `IndiscreteTailBlowUp X` with the underlying `PointBlowUp` when
`X` has a closed point. -/
def equivBlowUp [hX : HasClosedPoint X] :
    IndiscreteTailBlowUp X ≃ₜ
      PointBlowUp (WedgeAt X unitInterval (ClosedPointWedge.canonicalBasepoint hX) 1)
        (WedgeAt.inr (0 : unitInterval)) where
  toFun
    | ofBlowUp _ z => z
    | fallback h => (h hX).elim
  invFun := ofBlowUp hX
  left_inv
    | ofBlowUp _ _ => rfl
    | fallback h => (h hX).elim
  right_inv _ := rfl
  continuous_toFun := continuous_def.mpr fun _ hs _ ↦ hs
  continuous_invFun := continuous_def.mpr fun _ hs ↦ hs hX

/-- `IndiscreteTailBlowUp X` always has a closed point. -/
theorem hasClosedPoint : HasClosedPoint (IndiscreteTailBlowUp X) := by
  by_cases h : HasClosedPoint X
  · have : HasClosedPoint X := h
    refine (Homeomorph.hasClosedPoint_iff (equivBlowUp (X := X))).mpr ?_
    refine ⟨.of .glue, PointBlowUp.isClosed_singleton_of
      (WedgeAt.isClosed_singleton_glue (ClosedPointWedge.isClosed_canonicalBasepoint h)
        isClosed_singleton) ?_⟩
    intro heq
    have h01 : (0 : unitInterval) = 1 :=
      WedgeAt.inr_injective (heq.symm.trans WedgeAt.inr_base.symm)
    exact zero_ne_one h01
  · exact ⟨fallback h, ⟨fun h' ↦ (h h').elim⟩⟩

section Transfers

variable [hX : HasClosedPoint X]

private abbrev Base (X : Type u) [TopologicalSpace X] (hX : HasClosedPoint X) :=
  WedgeAt X unitInterval (ClosedPointWedge.canonicalBasepoint hX) (1 : unitInterval)

private abbrev Blow (X : Type u) [TopologicalSpace X] (hX : HasClosedPoint X) :=
  PointBlowUp (Base X hX) (WedgeAt.inr (0 : unitInterval))

/-- Continuous height map `φ : Blow X hX → ℝ` sending `X` to `1` and `t ∈ [0, 1]` to `t`. -/
private def tailHeight : Blow X hX → ℝ :=
  (WedgeAt.paste (fun _ : X ↦ (1 : ℝ)) (fun t : unitInterval ↦ (t : ℝ))) ∘ PointBlowUp.retract

private theorem continuous_tailHeight : Continuous (tailHeight (hX := hX)) :=
  (WedgeAt.continuous_paste continuous_const continuous_subtype_val rfl).comp
    PointBlowUp.continuous_retract

private theorem tailHeight_dup : tailHeight (hX := hX) .dup = 0 := by
  simp only [tailHeight, Function.comp_apply, PointBlowUp.retract_dup]
  rw [WedgeAt.paste_inr (fun _ : X ↦ (1 : ℝ)) (fun t : unitInterval ↦ (t : ℝ)) rfl]
  rfl

private theorem tailHeight_of_zero :
    tailHeight (hX := hX) (.of (WedgeAt.inr 0)) = 0 := tailHeight_dup

private theorem tailHeight_eq_of_lt_one {z : Blow X hX} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hz : tailHeight z = c) :
    z = .of (WedgeAt.inr ⟨c, hc0.le, hc1.le⟩) := by
  have hret : PointBlowUp.retract z = WedgeAt.inr ⟨c, hc0.le, hc1.le⟩ := by
    cases h : PointBlowUp.retract z with
    | glue =>
      have : tailHeight z = 1 := by
        simp only [tailHeight, Function.comp_apply, h]; rfl
      linarith
    | left x =>
      have : tailHeight z = 1 := by
        simp only [tailHeight, Function.comp_apply, h]; rfl
      linarith
    | right t =>
      have ht : (t.val : ℝ) = c := by
        simp only [tailHeight, Function.comp_apply, h] at hz; exact hz
      have hteq : t.val = ⟨c, hc0.le, hc1.le⟩ := Subtype.ext ht
      rw [← hteq, WedgeAt.inr_of_ne t.property]
  have hne : PointBlowUp.retract z ≠ WedgeAt.inr (0 : unitInterval) := by
    rw [hret]
    intro heq
    have := congrArg Subtype.val (WedgeAt.inr_injective heq)
    change c = 0 at this
    linarith
  rw [PointBlowUp.eq_of_of_retract_ne hne, hret]

/-- No injective path connects the two copies `dup` and `of (inr 0)` of the blown-up endpoint. -/
private theorem not_exists_injective_path_dup_of :
    ¬∃ γ : Path (PointBlowUp.dup : Blow X hX) (.of (WedgeAt.inr 0)), Function.Injective γ := by
  rintro ⟨γ, hγ⟩
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmid0 : mid ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [mid] at this
  have hmid1 : mid ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [mid] at this
  have hne_dup : γ mid ≠ .dup := fun h ↦ hmid0 (hγ (h.trans γ.source.symm))
  have hne_of0 : γ mid ≠ .of (WedgeAt.inr 0) := fun h ↦ hmid1 (hγ (h.trans γ.target.symm))
  have hret_ne : PointBlowUp.retract (γ mid) ≠ WedgeAt.inr (0 : unitInterval) := by
    intro h
    cases hz : γ mid with
    | dup => exact hne_dup hz
    | of w =>
      rw [hz] at h
      exact hne_of0 (hz.trans (congrArg PointBlowUp.of h))
  have hpos : 0 < tailHeight (γ mid) := by
    cases hw : PointBlowUp.retract (γ mid) with
    | glue =>
      have : tailHeight (γ mid) = 1 := by
        simp only [tailHeight, Function.comp_apply, hw]; rfl
      linarith
    | left x =>
      have : tailHeight (γ mid) = 1 := by
        simp only [tailHeight, Function.comp_apply, hw]; rfl
      linarith
    | right t =>
      have ht0 : t.val ≠ 0 := fun h ↦ hret_ne (hw.trans (by rw [← h, WedgeAt.inr_of_ne t.property]))
      have htpos : (0 : ℝ) < t.val := lt_of_le_of_ne t.val.property.1
        (fun h ↦ ht0 (Subtype.ext h.symm))
      simp only [tailHeight, Function.comp_apply, hw]
      exact htpos
  have hle1 : tailHeight (γ mid) ≤ 1 := by
    cases hw : PointBlowUp.retract (γ mid) with
    | glue =>
      have : tailHeight (γ mid) = 1 := by
        simp only [tailHeight, Function.comp_apply, hw]; rfl
      linarith
    | left x =>
      have : tailHeight (γ mid) = 1 := by
        simp only [tailHeight, Function.comp_apply, hw]; rfl
      linarith
    | right t =>
      simp only [tailHeight, Function.comp_apply, hw]
      exact t.val.property.2
  let c : ℝ := tailHeight (γ mid) / 2
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by change tailHeight (γ mid) / 2 < 1; linarith
  have hclt : c < tailHeight (γ mid) := by change tailHeight (γ mid) / 2 < _; linarith
  let f : unitInterval → ℝ := tailHeight ∘ γ
  have hf : Continuous f := continuous_tailHeight.comp γ.continuous
  have hf0 : f 0 = 0 := by change tailHeight (γ 0) = 0; rw [γ.source]; exact tailHeight_dup
  have hf1 : f 1 = 0 := by change tailHeight (γ 1) = 0; rw [γ.target]; exact tailHeight_of_zero
  have h0mid : (0 : unitInterval) ≤ mid := unitInterval.nonneg mid
  have hmid1le : mid ≤ 1 := unitInterval.le_one mid
  have hc_mem1 : c ∈ Icc (f 0) (f mid) := ⟨by linarith, hclt.le⟩
  obtain ⟨s₁, hs₁, hfs₁⟩ := intermediate_value_Icc h0mid hf.continuousOn hc_mem1
  have hc_mem2 : c ∈ Icc (f 1) (f mid) := ⟨by linarith, hclt.le⟩
  obtain ⟨s₂, hs₂, hfs₂⟩ := intermediate_value_Icc' hmid1le hf.continuousOn hc_mem2
  have heq : γ s₁ = γ s₂ :=
    (tailHeight_eq_of_lt_one hc0 hc1 hfs₁).trans (tailHeight_eq_of_lt_one hc0 hc1 hfs₂).symm
  have hs12 : s₁ = s₂ := hγ heq
  have hsmid : s₁ = mid := le_antisymm hs₁.2 (hs12 ▸ hs₂.1)
  rw [hsmid] at hfs₁
  change tailHeight (γ mid) = c at hfs₁
  linarith

/-- `IndiscreteTailBlowUp X` is never `T₀`. -/
theorem not_t0Space : ¬T0Space (IndiscreteTailBlowUp X) := fun h ↦
  PointBlowUp.not_t0Space ((Homeomorph.t0Space_iff (equivBlowUp (X := X))).mp h)

/-- `IndiscreteTailBlowUp X` is never arc-connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace (IndiscreteTailBlowUp X) := by
  intro h
  have hB : ArcConnectedSpace (Blow X hX) :=
    (Homeomorph.arcConnectedSpace_iff (equivBlowUp (X := X))).mp h
  exact not_exists_injective_path_dup_of (hB.exists_injective_path .dup (.of (WedgeAt.inr 0))
    (fun e ↦ by cases e))

/-- `IndiscreteTailBlowUp X` is never locally arc-connected. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace (IndiscreteTailBlowUp X) := by
  intro h
  have hB : LocallyArcConnectedSpace (Blow X hX) :=
    (Homeomorph.locallyArcConnectedSpace_iff (equivBlowUp (X := X))).mp h
  obtain ⟨V, hVo, hdupV, _, hVarc⟩ := hB.exists_open .dup univ isOpen_univ trivial
  have hofV : PointBlowUp.of (WedgeAt.inr (0 : unitInterval)) ∈ V := by
    rw [← PointBlowUp.preimage_retract_of_isOpen hVo] at hdupV ⊢
    exact hdupV
  obtain ⟨p, hp⟩ := hVarc.exists_injective_path ⟨.dup, hdupV⟩ ⟨.of (WedgeAt.inr 0), hofV⟩
    (fun e ↦ by cases congrArg Subtype.val e)
  exact not_exists_injective_path_dup_of
    ⟨p.map continuous_subtype_val, Subtype.val_injective.comp hp⟩

/-- `IndiscreteTailBlowUp X` is never strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace (IndiscreteTailBlowUp X) := by
  intro h
  have hB : StronglyConnectedSpace (Blow X hX) :=
    (Homeomorph.stronglyConnectedSpace_iff (equivBlowUp (X := X))).mp h
  have h01 : tailHeight (hX := hX) .dup = tailHeight (hX := hX) (.of .glue) :=
    StronglyConnectedSpace.apply_eq_apply
      ⟨tailHeight (hX := hX), continuous_tailHeight⟩ .dup (.of .glue)
  have hd0 : tailHeight (hX := hX) .dup = 0 := tailHeight_dup
  have hg1 : tailHeight (hX := hX) (.of .glue) = 1 := rfl
  linarith

/-- `IndiscreteTailBlowUp X` is never totally path-disconnected. -/
theorem not_totallyPathDisconnectedSpace :
    ¬TotallyPathDisconnectedSpace (IndiscreteTailBlowUp X) := by
  intro h
  have hB : TotallyPathDisconnectedSpace (Blow X hX) :=
    (Homeomorph.totallyPathDisconnectedSpace_iff (equivBlowUp (X := X))).mp h
  have hpc : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  have hjoin : Joined (PointBlowUp.of (WedgeAt.inr (0 : unitInterval)) : Blow X hX)
      (.of (WedgeAt.inr 1)) :=
    (PathConnectedSpace.joined (0 : unitInterval) 1).map
      (PointBlowUp.continuous_of.comp WedgeAt.continuous_inr)
  have heq := TotallyPathDisconnectedSpace.eq_of_joined _ _ hjoin
  exact zero_ne_one (WedgeAt.inr_injective (PointBlowUp.of_injective heq))

/-- `IndiscreteTailBlowUp X` is never hyperconnected. -/
theorem not_preirreducibleSpace : ¬PreirreducibleSpace (IndiscreteTailBlowUp X) := by
  intro h
  have hB : PreirreducibleSpace (Blow X hX) :=
    (Homeomorph.preirreducibleSpace_iff (equivBlowUp (X := X))).mp h
  have h1 : IsOpen (PointBlowUp.retract ⁻¹'
      (WedgeAt.inr '' Ioo (0 : unitInterval) ⟨1 / 2, by norm_num, by norm_num⟩) :
      Set (Blow X hX)) :=
    (WedgeAt.isOpen_image_inr_of_notMem isOpen_Ioo (fun h ↦ by
      have : (1 : ℝ) < 1 / 2 := h.2; norm_num at this)).preimage PointBlowUp.continuous_retract
  have h2 : IsOpen (PointBlowUp.retract ⁻¹'
      (WedgeAt.inr '' Ioo (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) 1) :
      Set (Blow X hX)) :=
    (WedgeAt.isOpen_image_inr_of_notMem isOpen_Ioo (fun h ↦ lt_irrefl _ h.2)).preimage
      PointBlowUp.continuous_retract
  have hne1 : (univ ∩ (PointBlowUp.retract ⁻¹'
      (WedgeAt.inr '' Ioo (0 : unitInterval) ⟨1 / 2, by norm_num, by norm_num⟩) :
      Set (Blow X hX))).Nonempty :=
    ⟨.of (WedgeAt.inr ⟨1 / 4, by norm_num, by norm_num⟩), trivial,
      ⟨⟨1 / 4, by norm_num, by norm_num⟩,
        ⟨by change (0 : ℝ) < 1 / 4; norm_num, by change (1 / 4 : ℝ) < 1 / 2; norm_num⟩, rfl⟩⟩
  have hne2 : (univ ∩ (PointBlowUp.retract ⁻¹'
      (WedgeAt.inr '' Ioo (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) 1) :
      Set (Blow X hX))).Nonempty :=
    ⟨.of (WedgeAt.inr ⟨3 / 4, by norm_num, by norm_num⟩), trivial,
      ⟨⟨3 / 4, by norm_num, by norm_num⟩,
        ⟨by change (1 / 2 : ℝ) < 3 / 4; norm_num, by change (3 / 4 : ℝ) < 1; norm_num⟩, rfl⟩⟩
  obtain ⟨z, -, ⟨a, ha, haeq⟩, ⟨b, hb, hbeq⟩⟩ := hB.isPreirreducible_univ _ _ h1 h2 hne1 hne2
  have hab : a = b := WedgeAt.inr_injective (haeq.trans hbeq.symm)
  subst hab
  exact absurd (hb.1.trans ha.2) (lt_irrefl _)

/-- `IndiscreteTailBlowUp X` is never biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace (IndiscreteTailBlowUp X) := by
  intro h
  have hB : BiconnectedSpace (Blow X hX) :=
    (Homeomorph.biconnectedSpace_iff (equivBlowUp (X := X))).mp h
  let f : unitInterval → Blow X hX := PointBlowUp.of ∘ WedgeAt.inr
  have hf : Continuous f := PointBlowUp.continuous_of.comp WedgeAt.continuous_inr
  have hfinj : Function.Injective f := PointBlowUp.of_injective.comp WedgeAt.inr_injective
  let s₁ : Set unitInterval := Icc 0 ⟨1 / 3, by norm_num, by norm_num⟩
  let s₂ : Set unitInterval := Icc ⟨2 / 3, by norm_num, by norm_num⟩ 1
  have hdis : Disjoint (f '' s₁) (f '' s₂) := by
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hba : b = a := hfinj hab
    subst b
    have h1 : (a : ℝ) ≤ 1 / 3 := ha.2
    have h2 : (2 / 3 : ℝ) ≤ a := hb.1
    linarith
  rcases BiconnectedSpace.subsingleton_or_subsingleton
      (isPreconnected_Icc.image f hf.continuousOn)
      (isPreconnected_Icc.image f hf.continuousOn) hdis with hs1 | hs2
  · have := hfinj (hs1 (mem_image_of_mem f ⟨le_rfl, by change (0 : ℝ) ≤ 1 / 3; norm_num⟩)
      (mem_image_of_mem f ⟨by change (0 : ℝ) ≤ 1 / 3; norm_num, le_rfl⟩))
    have := congrArg Subtype.val this
    norm_num at this
  · have := hfinj (hs2 (mem_image_of_mem f ⟨le_rfl, by change (2 / 3 : ℝ) ≤ 1; norm_num⟩)
      (mem_image_of_mem f ⟨by change (2 / 3 : ℝ) ≤ 1; norm_num, le_rfl⟩))
    have := congrArg Subtype.val this
    norm_num at this

/-- `IndiscreteTailBlowUp X` is never zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace (IndiscreteTailBlowUp X) := by
  intro h
  have hB : ZeroDimensionalSpace (Blow X hX) :=
    (Homeomorph.zeroDimensionalSpace_iff (equivBlowUp (X := X))).mp h
  have hI : ZeroDimensionalSpace unitInterval :=
    zeroDimensionalSpace_of_isInducing
      ((PointBlowUp.isEmbedding_of (p := WedgeAt.inr (0 : unitInterval))).isInducing.comp
        (WedgeAt.isClosedEmbedding_inr (y₀ := (1 : unitInterval))
          (ClosedPointWedge.isClosed_canonicalBasepoint hX)).isInducing)
  have htd : TotallyDisconnectedSpace unitInterval := inferInstance
  exact zero_ne_one (htd.isTotallyDisconnected_univ _ (subset_univ _) isPreconnected_univ
    trivial trivial)

/-- Regularity is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem regularSpace_iff : RegularSpace (IndiscreteTailBlowUp X) ↔ RegularSpace X := by
  rw [Homeomorph.regularSpace_iff (equivBlowUp (X := X)), PointBlowUp.regularSpace_iff,
    WedgeAt.regularSpace_iff (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Complete regularity is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem completelyRegularSpace_iff :
    CompletelyRegularSpace (IndiscreteTailBlowUp X) ↔ CompletelyRegularSpace X := by
  rw [Homeomorph.completelyRegularSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.completelyRegularSpace_iff,
    WedgeAt.completelyRegularSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Normality is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem normalSpace_iff : NormalSpace (IndiscreteTailBlowUp X) ↔ NormalSpace X := by
  rw [Homeomorph.normalSpace_iff (equivBlowUp (X := X)), PointBlowUp.normalSpace_iff,
    WedgeAt.normalSpace_iff (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Complete normality is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem completelyNormalSpace_iff :
    CompletelyNormalSpace (IndiscreteTailBlowUp X) ↔ CompletelyNormalSpace X := by
  rw [Homeomorph.completelyNormalSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.completelyNormalSpace_iff,
    WedgeAt.completelyNormalSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Perfect normality is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem perfectlyNormalSpace_iff :
    PerfectlyNormalSpace (IndiscreteTailBlowUp X) ↔ PerfectlyNormalSpace X := by
  rw [Homeomorph.perfectlyNormalSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.perfectlyNormalSpace_iff,
    WedgeAt.perfectlyNormalSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Connectedness is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem preconnectedSpace_iff :
    PreconnectedSpace (IndiscreteTailBlowUp X) ↔ PreconnectedSpace X := by
  rw [Homeomorph.preconnectedSpace_iff (equivBlowUp (X := X)), PointBlowUp.preconnectedSpace_iff,
    WedgeAt.preconnectedSpace_iff]
  exact and_iff_left inferInstance

/-- Path connectedness is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem pathPreconnectedSpace_iff :
    PathPreconnectedSpace (IndiscreteTailBlowUp X) ↔ PathPreconnectedSpace X := by
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  have : PathPreconnectedSpace unitInterval := ⟨PathConnectedSpace.joined⟩
  rw [Homeomorph.pathPreconnectedSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.pathPreconnectedSpace_iff, WedgeAt.pathPreconnectedSpace_iff]
  exact and_iff_left inferInstance

/-- Local connectedness is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem locallyConnectedSpace_iff :
    LocallyConnectedSpace (IndiscreteTailBlowUp X) ↔ LocallyConnectedSpace X := by
  have : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : LocallyConnectedSpace unitInterval := inferInstance
  rw [Homeomorph.locallyConnectedSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.locallyConnectedSpace_iff,
    WedgeAt.locallyConnectedSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Local path connectedness is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem locallyPathConnectedSpace_iff :
    LocallyPathConnectedSpace (IndiscreteTailBlowUp X) ↔ LocallyPathConnectedSpace X := by
  have : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  rw [Homeomorph.locallyPathConnectedSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.locallyPathConnectedSpace_iff,
    WedgeAt.locallyPathConnectedSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Countable metacompactness is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem countablyMetacompactSpace_iff :
    CountablyMetacompactSpace (IndiscreteTailBlowUp X) ↔ CountablyMetacompactSpace X := by
  rw [Homeomorph.countablyMetacompactSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.countablyMetacompactSpace_iff,
    WedgeAt.countablyMetacompactSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

end Transfers

end IndiscreteTailBlowUp

/-! ### Indiscrete loop blow-up -/

/-- The indiscrete loop blow-up of `X`: when `X` has a closed point, wedges `X` at its canonical
closed point with `Circle` at `1` and blows up the antipodal point `-1` into an indiscrete pair;
otherwise a degenerate singleton. -/
inductive IndiscreteLoopBlowUp (X : Type u) [TopologicalSpace X] : Type u
  | ofBlowUp (h : HasClosedPoint X)
      (z : PointBlowUp (WedgeAt X Circle (ClosedPointWedge.canonicalBasepoint h) (1 : Circle))
        (WedgeAt.inr (-1 : Circle))) : IndiscreteLoopBlowUp X
  | fallback (h : ¬HasClosedPoint X) : IndiscreteLoopBlowUp X

namespace IndiscreteLoopBlowUp

variable {X : Type u} [TopologicalSpace X]

/-- Topology on `IndiscreteLoopBlowUp X`. -/
instance : TopologicalSpace (IndiscreteLoopBlowUp X) where
  IsOpen s := ∀ h : HasClosedPoint X, IsOpen (ofBlowUp h ⁻¹' s)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ hs ht h := (hs h).inter (ht h)
  isOpen_sUnion S hS h := by
    rw [preimage_sUnion]
    exact isOpen_biUnion fun s hs ↦ hS s hs h

/-- `IndiscreteLoopBlowUp X` is always nonempty. -/
instance : Nonempty (IndiscreteLoopBlowUp X) := by
  by_cases h : HasClosedPoint X
  · exact ⟨ofBlowUp h .dup⟩
  · exact ⟨fallback h⟩

/-- Homeomorphism identifying `IndiscreteLoopBlowUp X` with the underlying `PointBlowUp` when
`X` has a closed point. -/
def equivBlowUp [hX : HasClosedPoint X] :
    IndiscreteLoopBlowUp X ≃ₜ
      PointBlowUp (WedgeAt X Circle (ClosedPointWedge.canonicalBasepoint hX) (1 : Circle))
        (WedgeAt.inr (-1 : Circle)) where
  toFun
    | ofBlowUp _ z => z
    | fallback h => (h hX).elim
  invFun := ofBlowUp hX
  left_inv
    | ofBlowUp _ _ => rfl
    | fallback h => (h hX).elim
  right_inv _ := rfl
  continuous_toFun := continuous_def.mpr fun _ hs _ ↦ hs
  continuous_invFun := continuous_def.mpr fun _ hs ↦ hs hX

private theorem neg_one_ne_one_circle : (-1 : Circle) ≠ (1 : Circle) := by
  intro h
  have h1 := congrArg Subtype.val h
  change (-1 : ℂ) = 1 at h1
  norm_num at h1

/-- `IndiscreteLoopBlowUp X` always has a closed point. -/
theorem hasClosedPoint : HasClosedPoint (IndiscreteLoopBlowUp X) := by
  by_cases h : HasClosedPoint X
  · have : HasClosedPoint X := h
    refine (Homeomorph.hasClosedPoint_iff (equivBlowUp (X := X))).mpr ?_
    refine ⟨.of .glue, PointBlowUp.isClosed_singleton_of
      (WedgeAt.isClosed_singleton_glue (ClosedPointWedge.isClosed_canonicalBasepoint h)
        isClosed_singleton) ?_⟩
    intro heq
    exact neg_one_ne_one_circle (WedgeAt.inr_injective (heq.symm.trans WedgeAt.inr_base.symm))
  · exact ⟨fallback h, ⟨fun h' ↦ (h h').elim⟩⟩

section Transfers

variable [hX : HasClosedPoint X]

private abbrev Base (X : Type u) [TopologicalSpace X] (hX : HasClosedPoint X) :=
  WedgeAt X Circle (ClosedPointWedge.canonicalBasepoint hX) (1 : Circle)

private abbrev Blow (X : Type u) [TopologicalSpace X] (hX : HasClosedPoint X) :=
  PointBlowUp (Base X hX) (WedgeAt.inr (-1 : Circle))

/-- Continuous map `loopIm : Blow X hX → ℝ` sending `X` to `0` and `c ∈ Circle` to `c.val.im`. -/
private def loopIm : Blow X hX → ℝ :=
  (WedgeAt.paste (fun _ : X ↦ (0 : ℝ)) (fun c : Circle ↦ (c : ℂ).im)) ∘ PointBlowUp.retract

private theorem continuous_circle_coe : Continuous (fun c : Circle ↦ (c : ℂ)) :=
  continuous_induced_dom

private theorem continuous_loopIm : Continuous (loopIm (hX := hX)) :=
  (WedgeAt.continuous_paste continuous_const
    (Complex.continuous_im.comp continuous_circle_coe)
    (show (0 : ℝ) = ((1 : Circle) : ℂ).im by simp)).comp
    PointBlowUp.continuous_retract

/-- On the open left semicircle `{c : Circle | (c : ℂ).re < 0}`, `c ↦ (c : ℂ).im` is injective. -/
private theorem circle_eq_of_im_eq_of_re_neg {c₁ c₂ : Circle}
    (h1 : (c₁ : ℂ).re < 0) (h2 : (c₂ : ℂ).re < 0) (him : (c₁ : ℂ).im = (c₂ : ℂ).im) :
    c₁ = c₂ := by
  have hnorm1 : ‖(c₁ : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp c₁.property
  have hnorm2 : ‖(c₂ : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp c₂.property
  have hn1 : (c₁ : ℂ).re ^ 2 + (c₁ : ℂ).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (c₁ : ℂ)
    rw [hnorm1, Complex.normSq_apply] at this
    nlinarith
  have hn2 : (c₂ : ℂ).re ^ 2 + (c₂ : ℂ).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (c₂ : ℂ)
    rw [hnorm2, Complex.normSq_apply] at this
    nlinarith
  have hsq : (c₁ : ℂ).re ^ 2 = (c₂ : ℂ).re ^ 2 := by rw [him] at hn1; linarith
  have hre : (c₁ : ℂ).re = (c₂ : ℂ).re := by nlinarith
  exact Subtype.ext (Complex.ext hre him)

/-- `IndiscreteLoopBlowUp X` is never `T₀`. -/
theorem not_t0Space : ¬T0Space (IndiscreteLoopBlowUp X) := fun h ↦
  PointBlowUp.not_t0Space ((Homeomorph.t0Space_iff (equivBlowUp (X := X))).mp h)

/-- `IndiscreteLoopBlowUp X` is never locally arc-connected. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace (IndiscreteLoopBlowUp X) := by
  intro h
  have hB : LocallyArcConnectedSpace (Blow X hX) :=
    (Homeomorph.locallyArcConnectedSpace_iff (equivBlowUp (X := X))).mp h
  let S : Set Circle := {c : Circle | (c : ℂ).re < 0}
  have hSo : IsOpen S :=
    isOpen_lt (Complex.continuous_re.comp continuous_circle_coe) continuous_const
  have h1S : (1 : Circle) ∉ S := by
    change ¬((1 : ℂ).re < 0); norm_num
  have hm1S : (-1 : Circle) ∈ S := by
    change ((-1 : ℂ).re < 0); norm_num
  let W : Set (Blow X hX) := PointBlowUp.retract ⁻¹' (WedgeAt.inr '' S)
  have hWo : IsOpen W :=
    (WedgeAt.isOpen_image_inr_of_notMem hSo h1S).preimage PointBlowUp.continuous_retract
  obtain ⟨V, hVo, hdupV, hVW, hVarc⟩ := hB.exists_open .dup W hWo ⟨-1, hm1S, rfl⟩
  have hofV : PointBlowUp.of (WedgeAt.inr (-1 : Circle)) ∈ V := by
    rw [← PointBlowUp.preimage_retract_of_isOpen hVo] at hdupV ⊢
    exact hdupV
  obtain ⟨p, hp⟩ := hVarc.exists_injective_path ⟨.dup, hdupV⟩ ⟨.of (WedgeAt.inr (-1)), hofV⟩
    (fun e ↦ by cases congrArg Subtype.val e)
  let γ : Path (PointBlowUp.dup : Blow X hX) (.of (WedgeAt.inr (-1))) :=
    p.map continuous_subtype_val
  have hγ : Function.Injective γ := Subtype.val_injective.comp hp
  have hγW : ∀ t, γ t ∈ W := fun t ↦ hVW (p t).property
  have hcircle : ∀ t, ∃ c ∈ S, PointBlowUp.retract (γ t) = WedgeAt.inr c := fun t ↦ by
    obtain ⟨c, hcS, hc⟩ := hγW t
    exact ⟨c, hcS, hc.symm⟩
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmid0 : mid ≠ 0 := by intro e; have := congrArg Subtype.val e; norm_num [mid] at this
  have hmid1 : mid ≠ 1 := by intro e; have := congrArg Subtype.val e; norm_num [mid] at this
  have hne_dup : γ mid ≠ .dup := fun e ↦ hmid0 (hγ (e.trans γ.source.symm))
  have hne_of : γ mid ≠ .of (WedgeAt.inr (-1)) := fun e ↦ hmid1 (hγ (e.trans γ.target.symm))
  obtain ⟨cm, hcmS, hcm⟩ := hcircle mid
  have hcm_ne : cm ≠ -1 := by
    intro heq
    rw [heq] at hcm
    cases hz : γ mid with
    | dup => exact hne_dup hz
    | of w => rw [hz] at hcm; exact hne_of (hz.trans (congrArg PointBlowUp.of hcm))
  have hcm_im_ne : (cm : ℂ).im ≠ 0 := by
    intro him
    exact hcm_ne (circle_eq_of_im_eq_of_re_neg hcmS hm1S (by simpa using him))
  let f : unitInterval → ℝ := loopIm ∘ γ
  have hf : Continuous f := continuous_loopIm.comp γ.continuous
  have hf0 : f 0 = 0 := by
    simp only [f, loopIm, Function.comp_apply, γ.source, PointBlowUp.retract_dup]
    rw [WedgeAt.paste_inr (fun _ : X ↦ (0 : ℝ)) (fun c : Circle ↦ (c : ℂ).im)
      (show (0 : ℝ) = ((1 : Circle) : ℂ).im by simp)]
    simp
  have hf1 : f 1 = 0 := by
    simp only [f, loopIm, Function.comp_apply, γ.target, PointBlowUp.retract_of]
    rw [WedgeAt.paste_inr (fun _ : X ↦ (0 : ℝ)) (fun c : Circle ↦ (c : ℂ).im)
      (show (0 : ℝ) = ((1 : Circle) : ℂ).im by simp)]
    simp
  have hfmid : f mid = (cm : ℂ).im := by
    simp only [f, loopIm, Function.comp_apply, hcm]
    rw [WedgeAt.paste_inr (fun _ : X ↦ (0 : ℝ)) (fun c : Circle ↦ (c : ℂ).im)
      (show (0 : ℝ) = ((1 : Circle) : ℂ).im by simp)]
  have h_eq_of_f_eq : ∀ {s₁ s₂ : unitInterval}, f s₁ = f s₂ → f s₁ ≠ 0 → γ s₁ = γ s₂ := by
    intro s₁ s₂ hfeq hfne
    obtain ⟨c₁, hc₁S, hc₁⟩ := hcircle s₁
    obtain ⟨c₂, hc₂S, hc₂⟩ := hcircle s₂
    have hf1' : f s₁ = (c₁ : ℂ).im := by
      simp only [f, loopIm, Function.comp_apply, hc₁]
      rw [WedgeAt.paste_inr (fun _ : X ↦ (0 : ℝ)) (fun c : Circle ↦ (c : ℂ).im)
        (show (0 : ℝ) = ((1 : Circle) : ℂ).im by simp)]
    have hf2' : f s₂ = (c₂ : ℂ).im := by
      simp only [f, loopIm, Function.comp_apply, hc₂]
      rw [WedgeAt.paste_inr (fun _ : X ↦ (0 : ℝ)) (fun c : Circle ↦ (c : ℂ).im)
        (show (0 : ℝ) = ((1 : Circle) : ℂ).im by simp)]
    have hc12 : c₁ = c₂ :=
      circle_eq_of_im_eq_of_re_neg hc₁S hc₂S (hf1'.symm.trans (hfeq.trans hf2'))
    have hc1_ne : c₁ ≠ -1 := by
      intro e; rw [e] at hf1'
      exact hfne (hf1'.trans (by simp))
    have hret1_ne : PointBlowUp.retract (γ s₁) ≠ WedgeAt.inr (-1 : Circle) := by
      rw [hc₁]; exact fun e ↦ hc1_ne (WedgeAt.inr_injective e)
    have hret2_ne : PointBlowUp.retract (γ s₂) ≠ WedgeAt.inr (-1 : Circle) := by
      rw [hc₂, ← hc12]; exact fun e ↦ hc1_ne (WedgeAt.inr_injective e)
    rw [PointBlowUp.eq_of_of_retract_ne hret1_ne, PointBlowUp.eq_of_of_retract_ne hret2_ne,
      hc₁, hc₂, hc12]
  have h0mid : (0 : unitInterval) ≤ mid := unitInterval.nonneg mid
  have hmid1le : mid ≤ 1 := unitInterval.le_one mid
  let c : ℝ := f mid / 2
  have hc_ne : c ≠ 0 := by
    change f mid / 2 ≠ 0; rw [hfmid]; exact div_ne_zero hcm_im_ne two_ne_zero
  rcases lt_or_gt_of_ne hcm_im_ne with hneg | hpos
  · have hfmid_neg : f mid < 0 := hfmid.symm ▸ hneg
    have h1 : c ∈ Icc (f mid) (f 0) := ⟨by change f mid ≤ f mid / 2; linarith,
      by change f mid / 2 ≤ f 0; linarith⟩
    have h2 : c ∈ Icc (f mid) (f 1) := ⟨by change f mid ≤ f mid / 2; linarith,
      by change f mid / 2 ≤ f 1; linarith⟩
    obtain ⟨s₁, hs₁, hfs₁⟩ := intermediate_value_Icc' h0mid hf.continuousOn h1
    obtain ⟨s₂, hs₂, hfs₂⟩ := intermediate_value_Icc hmid1le hf.continuousOn h2
    have hs12 : s₁ = s₂ := hγ (h_eq_of_f_eq (hfs₁.trans hfs₂.symm) (hfs₁.symm ▸ hc_ne))
    have hsmid : s₁ = mid := le_antisymm hs₁.2 (hs12 ▸ hs₂.1)
    rw [hsmid] at hfs₁
    change f mid = f mid / 2 at hfs₁
    linarith
  · have hfmid_pos : 0 < f mid := hfmid.symm ▸ hpos
    have h1 : c ∈ Icc (f 0) (f mid) := ⟨by change f 0 ≤ f mid / 2; linarith,
      by change f mid / 2 ≤ f mid; linarith⟩
    have h2 : c ∈ Icc (f 1) (f mid) := ⟨by change f 1 ≤ f mid / 2; linarith,
      by change f mid / 2 ≤ f mid; linarith⟩
    obtain ⟨s₁, hs₁, hfs₁⟩ := intermediate_value_Icc h0mid hf.continuousOn h1
    obtain ⟨s₂, hs₂, hfs₂⟩ := intermediate_value_Icc' hmid1le hf.continuousOn h2
    have hs12 : s₁ = s₂ := hγ (h_eq_of_f_eq (hfs₁.trans hfs₂.symm) (hfs₁.symm ▸ hc_ne))
    have hsmid : s₁ = mid := le_antisymm hs₁.2 (hs12 ▸ hs₂.1)
    rw [hsmid] at hfs₁
    change f mid = f mid / 2 at hfs₁
    linarith

/-- Circle parametrization `s ↦ exp(i (π + 2π s))` starting and ending at `-1`, passing `1` at
`s = 1/2`. -/
private def circleLoop (s : ℝ) : Circle := Circle.exp (π + 2 * π * s)

private theorem continuous_circleLoop : Continuous circleLoop := by
  unfold circleLoop; fun_prop

private theorem circleLoop_zero : circleLoop 0 = -1 := by
  apply Subtype.ext
  simp [circleLoop, Circle.coe_exp, Complex.exp_pi_mul_I]

private theorem circleLoop_one : circleLoop 1 = -1 := by
  apply Subtype.ext
  have h : π + 2 * π * (1 : ℝ) = π + 2 * π := by ring
  rw [circleLoop, h, Circle.exp_add_two_pi]
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

private theorem circleLoop_half : circleLoop (1 / 2) = 1 := by
  apply Subtype.ext
  have h : π + 2 * π * (1 / 2 : ℝ) = 2 * π := by ring
  rw [circleLoop, h]
  simp

private theorem circleLoop_injOn_Ico : InjOn circleLoop (Ico (0 : ℝ) 1) := by
  intro s hs t ht he
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hmem : ∀ u ∈ Ico (0 : ℝ) 1, π + 2 * π * u ∈ Ico π (π + 2 * π) := fun u hu ↦
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hh := Circle.exp_injOn_Ico (a := π) (b := π + 2 * π) (by linarith) (hmem s hs) (hmem t ht) he
  linarith [mul_left_cancel₀ hpi.ne' (show 2 * π * s = 2 * π * t by linarith)]

private theorem exists_circleLoop_of_ne_neg_one {c : Circle} (hc : c ≠ -1) :
    ∃ s ∈ Ioo (0 : ℝ) 1, circleLoop s = c := by
  let θ : ℝ := Complex.arg (c : ℂ)
  have hθ_gt : -π < θ := Complex.neg_pi_lt_arg (c : ℂ)
  have hθ_le : θ ≤ π := Complex.arg_le_pi (c : ℂ)
  have hnorm : ‖(c : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp c.property
  have hθ_ne : θ ≠ π := by
    intro hpi
    have hcval : (c : ℂ) = -1 := by
      have := Complex.norm_mul_exp_arg_mul_I (c : ℂ)
      rw [hnorm, Complex.ofReal_one, one_mul] at this
      rw [← this, show Complex.arg (c : ℂ) = π from hpi, Complex.exp_pi_mul_I]
    exact hc (Subtype.ext hcval)
  have hθ_lt : θ < π := lt_of_le_of_ne hθ_le hθ_ne
  let s : ℝ := (θ + π) / (2 * π)
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  have hs0 : 0 < s := div_pos (by linarith) (by positivity)
  have hs1 : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
  have harg : π + 2 * π * s = θ + 2 * π := by
    dsimp only [s]; field_simp [hpi_pos.ne']; ring
  unfold circleLoop
  rw [harg, Circle.exp_add_two_pi]
  apply Subtype.ext
  have := Complex.norm_mul_exp_arg_mul_I (c : ℂ)
  rw [hnorm, Complex.ofReal_one, one_mul] at this
  exact this

/-- Injective path in `Blow X hX` from `dup` to `of glue` along the lower half of `Circle`. -/
private def dupToGluePath : Path (PointBlowUp.dup : Blow X hX) (.of .glue) where
  toFun t := if t = 0 then .dup else .of (WedgeAt.inr (circleLoop ((t : ℝ) / 2)))
  continuous_toFun := by
    rw [PointBlowUp.continuous_iff_retract]
    have hcont : Continuous fun t : unitInterval ↦
        WedgeAt.inr (X := X) (x₀ := ClosedPointWedge.canonicalBasepoint hX) (y₀ := (1 : Circle))
          (circleLoop ((t : ℝ) / 2)) :=
      WedgeAt.continuous_inr.comp (continuous_circleLoop.comp (continuous_subtype_val.div_const 2))
    convert hcont using 1
    ext t
    by_cases h0 : t = 0
    · subst h0; simp [circleLoop_zero]
    · simp [h0]
  source' := by simp
  target' := by
    have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero
    simp only [h10, ↓reduceIte, Set.Icc.coe_one, circleLoop_half, WedgeAt.inr_base]

private theorem dupToGluePath_injective : Function.Injective (dupToGluePath (hX := hX)) := by
  intro s t hst
  by_cases hs : s = 0 <;> by_cases ht : t = 0
  · exact hs.trans ht.symm
  · simp [dupToGluePath, hs, ht] at hst
  · simp [dupToGluePath, hs, ht] at hst
  · simp only [dupToGluePath, Path.coe_mk_mk, hs, ht, ↓reduceIte] at hst
    have hc := WedgeAt.inr_injective (PointBlowUp.of_injective hst)
    have hmem : ∀ u : unitInterval, (u : ℝ) / 2 ∈ Ico (0 : ℝ) 1 := fun u ↦
      ⟨by linarith [u.property.1], by linarith [u.property.2]⟩
    have hdiv := circleLoop_injOn_Ico (hmem s) (hmem t) hc
    exact Subtype.ext (by linarith)

/-- Arc connectedness of `Blow X hX` passes down to `X`. -/
private theorem arcConnectedSpace_of_blow [h : ArcConnectedSpace (Blow X hX)] :
    ArcConnectedSpace X := by
  have hx₀ := ClosedPointWedge.isClosed_canonicalBasepoint hX
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨p, hp⟩ := h.exists_injective_path
    (.of (WedgeAt.inl a)) (.of (WedgeAt.inl b))
    (fun e ↦ hab (WedgeAt.inl_injective (PointBlowUp.of_injective e)))
  let q : Path (WedgeAt.inl a : Base X hX) (WedgeAt.inl b) :=
    p.map PointBlowUp.continuous_retract
  have hnoC : ∀ t : unitInterval, q t ∈ range (WedgeAt.inl (Y := Circle)
      (x₀ := ClosedPointWedge.canonicalBasepoint hX) (y₀ := (1 : Circle))) := by
    intro t
    by_contra hnot
    let S : Set unitInterval := q ⁻¹' (WedgeAt.inr '' ({(1 : Circle)}ᶜ : Set Circle))
    have hopen : IsOpen S :=
      (WedgeAt.isOpen_image_inr_of_notMem isClosed_singleton.isOpen_compl
        (by simp)).preimage q.continuous
    have htS : t ∈ S := by
      cases hqt : q t with
      | glue => exact False.elim (hnot ⟨_, WedgeAt.inl_base.trans hqt.symm⟩)
      | left x => exact False.elim (hnot ⟨x.val, (WedgeAt.inl_of_ne x.property).trans hqt.symm⟩)
      | right c => exact ⟨c.val, c.property, (WedgeAt.inr_of_ne c.property).trans hqt.symm⟩
    have h0_notS : (0 : unitInterval) ∉ S := by
      rintro ⟨c, hc, hceq⟩
      change WedgeAt.inr c = q 0 at hceq
      rw [q.source] at hceq
      exact hc (WedgeAt.inl_eq_inr_iff.mp hceq.symm).2
    have h1_notS : (1 : unitInterval) ∉ S := by
      rintro ⟨c, hc, hceq⟩
      change WedgeAt.inr c = q 1 at hceq
      rw [q.target] at hceq
      exact hc (WedgeAt.inl_eq_inr_iff.mp hceq.symm).2
    let L : Set unitInterval := {s | s ≤ t ∧ s ∉ S}
    let R : Set unitInterval := {s | t ≤ s ∧ s ∉ S}
    have hLcl : IsClosed L :=
      (isClosed_le continuous_id continuous_const).inter hopen.isClosed_compl
    have hRcl : IsClosed R :=
      (isClosed_le continuous_const continuous_id).inter hopen.isClosed_compl
    obtain ⟨s₁, hs₁⟩ := hLcl.isCompact.exists_isGreatest ⟨0, unitInterval.nonneg t, h0_notS⟩
    obtain ⟨s₂, hs₂⟩ := hRcl.isCompact.exists_isLeast ⟨1, unitInterval.le_one t, h1_notS⟩
    have hs₁_lt : s₁ < t := lt_of_le_of_ne hs₁.1.1 (fun e ↦ hs₁.1.2 (e ▸ htS))
    have hs₂_gt : t < s₂ := lt_of_le_of_ne hs₂.1.1 (fun e ↦ hs₂.1.2 (e.symm ▸ htS))
    have hmem_cl : ∀ s : unitInterval, s ∈ closure S → s ∉ S → q s = .glue := by
      intro s hscl hsnot
      have hq_cl :
          q s ∈ closure (WedgeAt.inr '' ({(1 : Circle)}ᶜ : Set Circle) : Set (Base X hX)) :=
        closure_mono (image_preimage_subset q _)
          (mem_closure_image q.continuous.continuousAt hscl)
      rw [WedgeAt.closure_image_inr hx₀] at hq_cl
      obtain ⟨c, _, hceq⟩ := hq_cl
      cases hqs : q s with
      | glue => rfl
      | left x =>
        rw [hqs] at hceq
        exact False.elim
          (x.property (WedgeAt.inl_eq_inr_iff.mp
            ((WedgeAt.inl_of_ne x.property).trans hceq.symm)).1)
      | right c' =>
        exact False.elim
          (hsnot ⟨c'.val, c'.property, (WedgeAt.inr_of_ne c'.property).trans hqs.symm⟩)
    have hs₁_cl : s₁ ∈ closure S := by
      rw [mem_closure_iff]
      intro W hW hs₁W
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW s₁ hs₁W
      let ε := min (δ / 2) ((t.val - s₁.val) / 2)
      have hε : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hs₁_lt))
      let u : unitInterval := ⟨s₁.val + ε, by linarith [s₁.property.1],
        by have : ε ≤ (t.val - s₁.val) / 2 := min_le_right _ _; linarith [t.property.2]⟩
      have hu_lt : u < t := by
        change s₁.val + ε < t.val
        have : ε ≤ (t.val - s₁.val) / 2 := min_le_right _ _
        linarith [show (s₁ : ℝ) < t from hs₁_lt]
      have hu_gt : s₁ < u := by change s₁.val < s₁.val + ε; linarith
      refine ⟨u, hball ?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have : ε ≤ δ / 2 := min_le_left _ _
        have : |(s₁.val + ε) - s₁.val| = ε := by rw [add_sub_cancel_left, abs_of_pos hε]
        change |(s₁.val + ε) - s₁.val| < δ; linarith
      · by_contra hu_not
        exact not_lt.mpr (hs₁.2 ⟨le_of_lt hu_lt, hu_not⟩) hu_gt
    have hs₂_cl : s₂ ∈ closure S := by
      rw [mem_closure_iff]
      intro W hW hs₂W
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW s₂ hs₂W
      let ε := min (δ / 2) ((s₂.val - t.val) / 2)
      have hε : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hs₂_gt))
      let u : unitInterval := ⟨s₂.val - ε,
        by have : ε ≤ (s₂.val - t.val) / 2 := min_le_right _ _; linarith [t.property.1],
        by linarith [s₂.property.2]⟩
      have hu_gt : t < u := by
        change t.val < s₂.val - ε
        have : ε ≤ (s₂.val - t.val) / 2 := min_le_right _ _
        linarith [show (t : ℝ) < s₂ from hs₂_gt]
      have hu_lt : u < s₂ := by change s₂.val - ε < s₂.val; linarith
      refine ⟨u, hball ?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have : ε ≤ δ / 2 := min_le_left _ _
        have : |(s₂.val - ε) - s₂.val| = ε := by
          rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]
        change |(s₂.val - ε) - s₂.val| < δ; linarith
      · by_contra hu_not
        exact not_lt.mpr (hs₂.2 ⟨le_of_lt hu_gt, hu_not⟩) hu_lt
    have hglue_ne : (WedgeAt.glue : Base X hX) ≠ WedgeAt.inr (-1 : Circle) := fun e ↦
      neg_one_ne_one_circle (WedgeAt.inr_injective (e.symm.trans WedgeAt.inr_base.symm))
    have hps₁ : p s₁ = .of .glue := by
      have h1 : PointBlowUp.retract (p s₁) = .glue := hmem_cl s₁ hs₁_cl hs₁.1.2
      exact (PointBlowUp.eq_of_of_retract_ne (h1.symm ▸ hglue_ne)).trans
        (congrArg PointBlowUp.of h1)
    have hps₂ : p s₂ = .of .glue := by
      have h2 : PointBlowUp.retract (p s₂) = .glue := hmem_cl s₂ hs₂_cl hs₂.1.2
      exact (PointBlowUp.eq_of_of_retract_ne (h2.symm ▸ hglue_ne)).trans
        (congrArg PointBlowUp.of h2)
    exact (ne_of_lt (hs₁_lt.trans hs₂_gt)) (hp (hps₁.trans hps₂.symm))
  refine ⟨(q.map WedgeAt.continuous_retractLeft).cast
    (WedgeAt.retractLeft_inl a).symm (WedgeAt.retractLeft_inl b).symm, ?_⟩
  intro s t hst
  obtain ⟨xs, hxs⟩ := hnoC s
  obtain ⟨xt, hxt⟩ := hnoC t
  change WedgeAt.retractLeft (q s) = WedgeAt.retractLeft (q t) at hst
  rw [← hxs, ← hxt, WedgeAt.retractLeft_inl, WedgeAt.retractLeft_inl] at hst
  have hqst : PointBlowUp.retract (p s) = PointBlowUp.retract (p t) :=
    hxs.symm.trans ((congrArg WedgeAt.inl hst).trans hxt)
  have hns : PointBlowUp.retract (p s) ≠ WedgeAt.inr (-1 : Circle) := by
    change q s ≠ WedgeAt.inr (-1 : Circle)
    rw [← hxs]
    intro e
    exact neg_one_ne_one_circle (WedgeAt.inl_eq_inr_iff.mp e).2
  have hpst : p s = p t := by
    have h1 := PointBlowUp.eq_of_of_retract_ne hns
    have h2 := PointBlowUp.eq_of_of_retract_ne (hqst ▸ hns)
    exact h1.trans ((congrArg PointBlowUp.of hqst).trans h2.symm)
  exact hp hpst

/-- Arc connectedness of `X` passes up to `Blow X hX`. -/
private theorem arcConnectedSpace_blow_of [hArcX : ArcConnectedSpace X] :
    ArcConnectedSpace (Blow X hX) := by
  have hx₀ := ClosedPointWedge.isClosed_canonicalBasepoint hX
  have hArcBase : ArcConnectedSpace (Base X hX) :=
    (WedgeAt.arcConnectedSpace_iff hx₀ isClosed_singleton).mpr ⟨hArcX, inferInstance⟩
  have from_dup : ∀ w : Base X hX,
      ∃ p : Path (PointBlowUp.dup : Blow X hX) (.of w), Function.Injective p := by
    intro w
    cases w with
    | glue => exact ⟨dupToGluePath, dupToGluePath_injective⟩
    | left x =>
      obtain ⟨q, hq⟩ := hArcX.exists_injective_path
        (ClosedPointWedge.canonicalBasepoint hX) x.val x.property.symm
      let b' : Path (PointBlowUp.of .glue : Blow X hX) (.of (.left x)) :=
        (q.map (PointBlowUp.continuous_of.comp WedgeAt.continuous_inl)).cast
          (congrArg PointBlowUp.of WedgeAt.inl_base).symm
          (congrArg PointBlowUp.of (WedgeAt.inl_of_ne x.property)).symm
      have hb' : Function.Injective b' :=
        (PointBlowUp.of_injective.comp WedgeAt.inl_injective).comp hq
      refine ⟨dupToGluePath.trans b',
        injective_path_trans dupToGluePath b' dupToGluePath_injective hb' ?_⟩
      intro s t hst
      by_cases hs0 : s = 0
      · simp [dupToGluePath, hs0, b'] at hst
      · simp only [dupToGluePath, Path.coe_mk_mk, hs0, ↓reduceIte, b', Path.cast_coe,
          Path.map_coe, Function.comp_apply] at hst
        have h1 := WedgeAt.inl_eq_inr_iff.mp (PointBlowUp.of_injective hst).symm
        have hqt : q t = ClosedPointWedge.canonicalBasepoint hX := h1.1
        have hcs : circleLoop ((s : ℝ) / 2) = 1 := h1.2
        have hmem : ∀ u : unitInterval, (u : ℝ) / 2 ∈ Ico (0 : ℝ) 1 := fun u ↦
          ⟨by linarith [u.property.1], by linarith [u.property.2]⟩
        have hs1 : s = 1 := by
          have hdiv := circleLoop_injOn_Ico (hmem s) (hmem 1) (hcs.trans circleLoop_half.symm)
          have h1val : ((1 : unitInterval) : ℝ) = 1 := rfl
          rw [h1val] at hdiv
          exact Subtype.ext (by linarith)
        exact ⟨hs1, hq (hqt.trans q.source.symm)⟩
    | right c =>
      by_cases hc : c.val = -1
      · let p : Path (PointBlowUp.dup : Blow X hX) (.of (.right c)) :=
          { toFun := fun t ↦ if t = 0 then .dup
              else .of (WedgeAt.inr (circleLoop (t : ℝ)))
            continuous_toFun := by
              rw [PointBlowUp.continuous_iff_retract]
              have hcont : Continuous fun t : unitInterval ↦
                  WedgeAt.inr (X := X) (x₀ := ClosedPointWedge.canonicalBasepoint hX)
                    (y₀ := (1 : Circle)) (circleLoop (t : ℝ)) :=
                WedgeAt.continuous_inr.comp (continuous_circleLoop.comp continuous_subtype_val)
              convert hcont using 1
              ext t
              by_cases h0 : t = 0
              · subst h0; simp [circleLoop_zero]
              · simp [h0]
            source' := by simp
            target' := by
              have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero
              simp [h10, circleLoop_one, ← hc, WedgeAt.inr_of_ne c.property] }
        refine ⟨p, fun s t hst ↦ ?_⟩
        by_cases hs0 : s = 0 <;> by_cases ht0 : t = 0
        · exact hs0.trans ht0.symm
        · simp [p, hs0, ht0] at hst
        · simp [p, hs0, ht0] at hst
        · simp only [p, Path.coe_mk_mk, hs0, ht0, ↓reduceIte] at hst
          have hce := WedgeAt.inr_injective (PointBlowUp.of_injective hst)
          by_cases hs1 : s = 1 <;> by_cases ht1 : t = 1
          · exact hs1.trans ht1.symm
          · exfalso
            rw [hs1, Set.Icc.coe_one, circleLoop_one] at hce
            have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e ↦ ht1 (Subtype.ext e))
            have := circleLoop_injOn_Ico ⟨le_rfl, zero_lt_one⟩ ⟨t.property.1, hlt⟩
              (circleLoop_zero.trans hce)
            exact ht0 (Subtype.ext this.symm)
          · exfalso
            rw [ht1, Set.Icc.coe_one, circleLoop_one] at hce
            have hlt : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun e ↦ hs1 (Subtype.ext e))
            have := circleLoop_injOn_Ico ⟨s.property.1, hlt⟩ ⟨le_rfl, zero_lt_one⟩
              (hce.trans circleLoop_zero.symm)
            exact hs0 (Subtype.ext this)
          · have hls : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun e ↦ hs1 (Subtype.ext e))
            have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e ↦ ht1 (Subtype.ext e))
            exact Subtype.ext (circleLoop_injOn_Ico ⟨s.property.1, hls⟩ ⟨t.property.1, hlt⟩ hce)
      · obtain ⟨r, ⟨hr0, hr1⟩, hcr⟩ := exists_circleLoop_of_ne_neg_one hc
        let p : Path (PointBlowUp.dup : Blow X hX) (.of (.right c)) :=
          { toFun := fun t ↦ if t = 0 then .dup
              else .of (WedgeAt.inr (circleLoop ((t : ℝ) * r)))
            continuous_toFun := by
              rw [PointBlowUp.continuous_iff_retract]
              have hcont : Continuous fun t : unitInterval ↦
                  WedgeAt.inr (X := X) (x₀ := ClosedPointWedge.canonicalBasepoint hX)
                    (y₀ := (1 : Circle)) (circleLoop ((t : ℝ) * r)) :=
                WedgeAt.continuous_inr.comp
                  (continuous_circleLoop.comp (continuous_subtype_val.mul continuous_const))
              convert hcont using 1
              ext t
              by_cases h0 : t = 0
              · subst h0; simp [circleLoop_zero]
              · simp [h0]
            source' := by simp
            target' := by
              have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero
              simp [h10, hcr, WedgeAt.inr_of_ne c.property] }
        refine ⟨p, fun s t hst ↦ ?_⟩
        by_cases hs0 : s = 0 <;> by_cases ht0 : t = 0
        · exact hs0.trans ht0.symm
        · simp [p, hs0, ht0] at hst
        · simp [p, hs0, ht0] at hst
        · simp only [p, Path.coe_mk_mk, hs0, ht0, ↓reduceIte] at hst
          have hce := WedgeAt.inr_injective (PointBlowUp.of_injective hst)
          have hmem : ∀ u : unitInterval, (u : ℝ) * r ∈ Ico (0 : ℝ) 1 := fun u ↦
            ⟨mul_nonneg u.property.1 hr0.le, by nlinarith [u.property.2]⟩
          have hmul := circleLoop_injOn_Ico (hmem s) (hmem t) hce
          exact Subtype.ext (mul_right_cancel₀ hr0.ne' hmul)
  refine ⟨fun a b hab ↦ ?_⟩
  cases a with
  | dup =>
    cases b with
    | dup => exact False.elim (hab rfl)
    | of w => exact from_dup w
  | of w =>
    cases b with
    | dup =>
      obtain ⟨p, hp⟩ := from_dup w
      refine ⟨p.symm, fun s t hst ↦ ?_⟩
      have hσ := congrArg Subtype.val (hp hst)
      simp only [unitInterval.coe_symm_eq] at hσ
      exact Subtype.ext (by linarith)
    | of w' =>
      have hne : w ≠ w' := fun e ↦ hab (congrArg PointBlowUp.of e)
      obtain ⟨p, hp⟩ := hArcBase.exists_injective_path w w' hne
      exact ⟨p.map PointBlowUp.continuous_of, PointBlowUp.of_injective.comp hp⟩

/-- Arc connectedness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem arcConnectedSpace_iff :
    ArcConnectedSpace (IndiscreteLoopBlowUp X) ↔ ArcConnectedSpace X := by
  rw [Homeomorph.arcConnectedSpace_iff (equivBlowUp (X := X))]
  exact ⟨fun _ ↦ arcConnectedSpace_of_blow, fun _ ↦ arcConnectedSpace_blow_of⟩

/-- `IndiscreteLoopBlowUp X` is never strongly connected. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace (IndiscreteLoopBlowUp X) := by
  intro h
  have hB : StronglyConnectedSpace (Blow X hX) :=
    (Homeomorph.stronglyConnectedSpace_iff (equivBlowUp (X := X))).mp h
  let f : C(Blow X hX, ℝ) :=
    ⟨(WedgeAt.paste (fun _ : X ↦ (1 : ℝ)) (fun c : Circle ↦ (c : ℂ).re)) ∘ PointBlowUp.retract,
      (WedgeAt.continuous_paste continuous_const
        (Complex.continuous_re.comp continuous_circle_coe)
        (show (1 : ℝ) = ((1 : Circle) : ℂ).re by simp)).comp
        PointBlowUp.continuous_retract⟩
  have h1 := StronglyConnectedSpace.apply_eq_apply f .dup (.of .glue)
  have hd : f .dup = -1 := by
    simp only [f, ContinuousMap.coe_mk, Function.comp_apply, PointBlowUp.retract_dup]
    rw [WedgeAt.paste_inr (fun _ : X ↦ (1 : ℝ)) (fun c : Circle ↦ (c : ℂ).re)
      (show (1 : ℝ) = ((1 : Circle) : ℂ).re by simp)]
    simp
  have hg : f (.of .glue) = 1 := rfl
  linarith

/-- `IndiscreteLoopBlowUp X` is never totally path-disconnected. -/
theorem not_totallyPathDisconnectedSpace :
    ¬TotallyPathDisconnectedSpace (IndiscreteLoopBlowUp X) := by
  intro h
  have hB : TotallyPathDisconnectedSpace (Blow X hX) :=
    (Homeomorph.totallyPathDisconnectedSpace_iff (equivBlowUp (X := X))).mp h
  have hjoin : Joined (PointBlowUp.of (WedgeAt.inr (-1 : Circle)) : Blow X hX)
      (.of (WedgeAt.inr 1)) :=
    (PathPreconnectedSpace.joined (-1 : Circle) 1).map
      (PointBlowUp.continuous_of.comp WedgeAt.continuous_inr)
  have heq := TotallyPathDisconnectedSpace.eq_of_joined _ _ hjoin
  exact neg_one_ne_one_circle (WedgeAt.inr_injective (PointBlowUp.of_injective heq))

/-- `IndiscreteLoopBlowUp X` is never hyperconnected. -/
theorem not_preirreducibleSpace : ¬PreirreducibleSpace (IndiscreteLoopBlowUp X) := by
  intro h
  have hB : PreirreducibleSpace (Blow X hX) :=
    (Homeomorph.preirreducibleSpace_iff (equivBlowUp (X := X))).mp h
  let S₁ : Set Circle := {c : Circle | 0 < (c : ℂ).im}
  let S₂ : Set Circle := {c : Circle | (c : ℂ).im < 0}
  have hS₁o : IsOpen S₁ :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_circle_coe)
  have hS₂o : IsOpen S₂ :=
    isOpen_lt (Complex.continuous_im.comp continuous_circle_coe) continuous_const
  have h1S₁ : (1 : Circle) ∉ S₁ := by change ¬((0 : ℝ) < (1 : ℂ).im); simp
  have h1S₂ : (1 : Circle) ∉ S₂ := by change ¬((1 : ℂ).im < 0); simp
  have h1 : IsOpen (PointBlowUp.retract ⁻¹' (WedgeAt.inr '' S₁) : Set (Blow X hX)) :=
    (WedgeAt.isOpen_image_inr_of_notMem hS₁o h1S₁).preimage PointBlowUp.continuous_retract
  have h2 : IsOpen (PointBlowUp.retract ⁻¹' (WedgeAt.inr '' S₂) : Set (Blow X hX)) :=
    (WedgeAt.isOpen_image_inr_of_notMem hS₂o h1S₂).preimage PointBlowUp.continuous_retract
  have hc₁ : Circle.exp (π / 2) ∈ S₁ := by
    change 0 < (Complex.exp (↑(π / 2) * Complex.I)).im
    rw [Complex.exp_mul_I]; simp
  have hc₂ : Circle.exp (-(π / 2)) ∈ S₂ := by
    change (Complex.exp (↑(-(π / 2)) * Complex.I)).im < 0
    rw [Complex.exp_mul_I]; simp
  obtain ⟨z, -, ⟨a, ha, haeq⟩, ⟨b, hb, hbeq⟩⟩ := hB.isPreirreducible_univ _ _ h1 h2
    ⟨.of (WedgeAt.inr (Circle.exp (π / 2))), trivial, ⟨_, hc₁, rfl⟩⟩
    ⟨.of (WedgeAt.inr (Circle.exp (-(π / 2)))), trivial, ⟨_, hc₂, rfl⟩⟩
  have hab : a = b := WedgeAt.inr_injective (haeq.trans hbeq.symm)
  subst hab
  have ha' : 0 < (a : ℂ).im := ha
  have hb' : (a : ℂ).im < 0 := hb
  linarith

/-- `IndiscreteLoopBlowUp X` is never biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace (IndiscreteLoopBlowUp X) := by
  intro h
  have hB : BiconnectedSpace (Blow X hX) :=
    (Homeomorph.biconnectedSpace_iff (equivBlowUp (X := X))).mp h
  let f : ℝ → Blow X hX := fun s ↦ PointBlowUp.of (WedgeAt.inr (circleLoop s))
  have hf : Continuous f :=
    PointBlowUp.continuous_of.comp (WedgeAt.continuous_inr.comp continuous_circleLoop)
  let s₁ : Set ℝ := Icc (1 / 8) (3 / 8)
  let s₂ : Set ℝ := Icc (5 / 8) (7 / 8)
  have hdis : Disjoint (f '' s₁) (f '' s₂) := by
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    dsimp only [s₁, s₂, mem_Icc] at ha hb
    have hc := WedgeAt.inr_injective (PointBlowUp.of_injective hab)
    have hEq := circleLoop_injOn_Ico ⟨by linarith [hb.1], by linarith [hb.2]⟩
      ⟨by linarith [ha.1], by linarith [ha.2]⟩ hc
    linarith [ha.2, hb.1]
  rcases BiconnectedSpace.subsingleton_or_subsingleton
      (isPreconnected_Icc.image f hf.continuousOn)
      (isPreconnected_Icc.image f hf.continuousOn) hdis with hs1 | hs2
  · have hc := WedgeAt.inr_injective (PointBlowUp.of_injective
      (hs1 (mem_image_of_mem f ⟨le_rfl, by norm_num⟩) (mem_image_of_mem f ⟨by norm_num, le_rfl⟩)))
    have hEq := circleLoop_injOn_Ico ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hc
    norm_num at hEq
  · have hc := WedgeAt.inr_injective (PointBlowUp.of_injective
      (hs2 (mem_image_of_mem f ⟨le_rfl, by norm_num⟩) (mem_image_of_mem f ⟨by norm_num, le_rfl⟩)))
    have hEq := circleLoop_injOn_Ico ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hc
    norm_num at hEq

/-- `IndiscreteLoopBlowUp X` is never zero-dimensional. -/
theorem not_zeroDimensionalSpace : ¬ZeroDimensionalSpace (IndiscreteLoopBlowUp X) := by
  intro h
  have hB : ZeroDimensionalSpace (Blow X hX) :=
    (Homeomorph.zeroDimensionalSpace_iff (equivBlowUp (X := X))).mp h
  have hC : ZeroDimensionalSpace Circle :=
    zeroDimensionalSpace_of_isInducing
      ((PointBlowUp.isEmbedding_of (p := WedgeAt.inr (-1 : Circle))).isInducing.comp
        (WedgeAt.isClosedEmbedding_inr (y₀ := (1 : Circle))
          (ClosedPointWedge.isClosed_canonicalBasepoint hX)).isInducing)
  have htd : TotallyDisconnectedSpace Circle := inferInstance
  exact neg_one_ne_one_circle (htd.isTotallyDisconnected_univ _ (subset_univ _)
    isPreconnected_univ trivial trivial)

/-- Regularity is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem regularSpace_iff : RegularSpace (IndiscreteLoopBlowUp X) ↔ RegularSpace X := by
  rw [Homeomorph.regularSpace_iff (equivBlowUp (X := X)), PointBlowUp.regularSpace_iff,
    WedgeAt.regularSpace_iff (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Complete regularity is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem completelyRegularSpace_iff :
    CompletelyRegularSpace (IndiscreteLoopBlowUp X) ↔ CompletelyRegularSpace X := by
  rw [Homeomorph.completelyRegularSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.completelyRegularSpace_iff,
    WedgeAt.completelyRegularSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Normality is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem normalSpace_iff : NormalSpace (IndiscreteLoopBlowUp X) ↔ NormalSpace X := by
  rw [Homeomorph.normalSpace_iff (equivBlowUp (X := X)), PointBlowUp.normalSpace_iff,
    WedgeAt.normalSpace_iff (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Complete normality is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem completelyNormalSpace_iff :
    CompletelyNormalSpace (IndiscreteLoopBlowUp X) ↔ CompletelyNormalSpace X := by
  rw [Homeomorph.completelyNormalSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.completelyNormalSpace_iff,
    WedgeAt.completelyNormalSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Perfect normality is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem perfectlyNormalSpace_iff :
    PerfectlyNormalSpace (IndiscreteLoopBlowUp X) ↔ PerfectlyNormalSpace X := by
  rw [Homeomorph.perfectlyNormalSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.perfectlyNormalSpace_iff,
    WedgeAt.perfectlyNormalSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Connectedness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem preconnectedSpace_iff :
    PreconnectedSpace (IndiscreteLoopBlowUp X) ↔ PreconnectedSpace X := by
  rw [Homeomorph.preconnectedSpace_iff (equivBlowUp (X := X)), PointBlowUp.preconnectedSpace_iff,
    WedgeAt.preconnectedSpace_iff]
  exact and_iff_left inferInstance

/-- Path connectedness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem pathPreconnectedSpace_iff :
    PathPreconnectedSpace (IndiscreteLoopBlowUp X) ↔ PathPreconnectedSpace X := by
  rw [Homeomorph.pathPreconnectedSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.pathPreconnectedSpace_iff, WedgeAt.pathPreconnectedSpace_iff]
  exact and_iff_left inferInstance

/-- Local connectedness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem locallyConnectedSpace_iff :
    LocallyConnectedSpace (IndiscreteLoopBlowUp X) ↔ LocallyConnectedSpace X := by
  rw [Homeomorph.locallyConnectedSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.locallyConnectedSpace_iff,
    WedgeAt.locallyConnectedSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Local path connectedness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem locallyPathConnectedSpace_iff :
    LocallyPathConnectedSpace (IndiscreteLoopBlowUp X) ↔ LocallyPathConnectedSpace X := by
  have : LocallyPathConnectedSpace Circle := inferInstance
  rw [Homeomorph.locallyPathConnectedSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.locallyPathConnectedSpace_iff,
    WedgeAt.locallyPathConnectedSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Countable metacompactness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem countablyMetacompactSpace_iff :
    CountablyMetacompactSpace (IndiscreteLoopBlowUp X) ↔ CountablyMetacompactSpace X := by
  rw [Homeomorph.countablyMetacompactSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.countablyMetacompactSpace_iff,
    WedgeAt.countablyMetacompactSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

end Transfers

end IndiscreteLoopBlowUp

end TopologyByExample
