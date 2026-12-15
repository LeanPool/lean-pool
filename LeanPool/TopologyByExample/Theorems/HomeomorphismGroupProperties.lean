/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import Mathlib.Topology.CompactOpen
public import LeanPool.TopologyByExample.Prelude
public import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance

/-!
# Homeomorphism group properties

This file defines eleven topological properties of the autohomeomorphism group `Homeo(X)`
(`X ≃ₜ X`) and its action on `X`, together with their invariance under homeomorphism across
arbitrary universes:

* `TopologyByExample.FiniteHomeomorphismGroup`: `X ≃ₜ X` is finite.
* `TopologyByExample.CountableHomeomorphismGroup`: `X ≃ₜ X` is countable.
* `TopologyByExample.AbelianHomeomorphismGroup`: any two autohomeomorphisms commute.
* `TopologyByExample.TorsionHomeomorphismGroup`: every autohomeomorphism has finite positive order.
* `TopologyByExample.CompactOpenHomeoGroup`: `X ≃ₜ X` with the compact-open topology inherited
  from `C(X, X)` has continuous composition and continuous inversion.
* `TopologyByExample.StronglyTwoHomogeneousSpace`: `Homeo(X)` acts 2-transitively on ordered pairs
  of distinct points.
* `TopologyByExample.UniquelyHomogeneousSpace`: `Homeo(X)` acts sharply transitively on `X`.
* `TopologyByExample.FinitelyManyOrbitsSpace`: `X / Homeo(X)` is finite.
* `TopologyByExample.OpenOrbitsSpace`: every `Homeo(X)`-orbit is open in `X`.
* `TopologyByExample.HomeomorphismFixedPointProperty`: every autohomeomorphism has a fixed point.
* `TopologyByExample.StronglyLocallyHomogeneousSpace`: Ford's strong local homogeneity (SLH).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample

universe u v

/-! ### Definitions -/

/-- A space has a finite homeomorphism group if the type `X ≃ₜ X` of autohomeomorphisms is
finite. -/
class FiniteHomeomorphismGroup (X : Type u) [TopologicalSpace X] : Prop where
  /-- Finiteness of the autohomeomorphism group. -/
  out : Finite (X ≃ₜ X)

/-- A space has a countable homeomorphism group if the type `X ≃ₜ X` of autohomeomorphisms is
countable. -/
class CountableHomeomorphismGroup (X : Type u) [TopologicalSpace X] : Prop where
  /-- Countability of the autohomeomorphism group. -/
  out : Countable (X ≃ₜ X)

/-- A space has an abelian homeomorphism group if any two autohomeomorphisms commute under
composition. -/
class AbelianHomeomorphismGroup (X : Type u) [TopologicalSpace X] : Prop where
  /-- Commutativity of composition in `Homeo(X)`. -/
  out : ∀ f g : X ≃ₜ X, f.trans g = g.trans f

/-- A space has a torsion (periodic) homeomorphism group if every autohomeomorphism has finite
positive order. -/
class TorsionHomeomorphismGroup (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every autohomeomorphism has a positive iterate equal to the identity. -/
  out : ∀ f : X ≃ₜ X, ∃ n : ℕ, 0 < n ∧ (f : X → X)^[n] = id

/-- The compact-open topology on `X ≃ₜ X`, induced from `C(X, X)` via
`Homeomorph.asContinuousMap`. -/
abbrev compactOpenHomeoTopology (X : Type u) [TopologicalSpace X] : TopologicalSpace (X ≃ₜ X) :=
  TopologicalSpace.induced Homeomorph.asContinuousMap inferInstance

/-- A space has a compact-open topological homeomorphism group if `X ≃ₜ X`, equipped with the
compact-open topology inherited from `C(X, X)`, has continuous composition and continuous
inversion. -/
class CompactOpenHomeoGroup (X : Type u) [TopologicalSpace X] : Prop where
  /-- Composition `(f, g) ↦ f.trans g` is continuous in the compact-open topology. -/
  continuous_comp :
    let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
    Continuous (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ p.1.trans p.2)
  /-- Inversion `f ↦ f.symm` is continuous in the compact-open topology. -/
  continuous_symm :
    let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
    Continuous (fun f : X ≃ₜ X ↦ f.symm)

/-- A space is strongly 2-homogeneous (2-transitive) if for any ordered pairs of distinct points
`(x₁, x₂)` and `(y₁, y₂)` there exists an autohomeomorphism sending `x₁ ↦ y₁` and `x₂ ↦ y₂`. -/
class StronglyTwoHomogeneousSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- 2-transitive action of `Homeo(X)` on distinct pairs. -/
  out : ∀ x₁ x₂ y₁ y₂ : X, x₁ ≠ x₂ → y₁ ≠ y₂ → ∃ h : X ≃ₜ X, h x₁ = y₁ ∧ h x₂ = y₂

/-- A space is uniquely homogeneous (sharply homogeneous) if for any two points `x` and `y` there
exists a unique autohomeomorphism mapping `x` to `y`. -/
class UniquelyHomogeneousSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Sharply transitive action of `Homeo(X)` on points. -/
  out : ∀ x y : X, ∃! h : X ≃ₜ X, h x = y

/-- The setoid identifying points of `X` that lie in the same `Homeo(X)`-orbit. -/
def homeoOrbitSetoid (X : Type u) [TopologicalSpace X] : Setoid X where
  r x y := ∃ h : X ≃ₜ X, h x = y
  iseqv :=
    ⟨fun x ↦ ⟨Homeomorph.refl X, rfl⟩,
     fun ⟨h, hh⟩ ↦ ⟨h.symm, by simp [← hh]⟩,
     fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₁.trans h₂, by simp [hh₁, hh₂]⟩⟩

/-- A space has finitely many homeomorphism orbits if the orbit space `X / Homeo(X)` is finite. -/
class FinitelyManyOrbitsSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Finiteness of the orbit quotient `X / Homeo(X)`. -/
  out : Finite (Quotient (homeoOrbitSetoid X))

/-- A space has open homeomorphism orbits if every `Homeo(X)`-orbit is open in `X`. -/
class OpenOrbitsSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every `Homeo(X)`-orbit is open. -/
  out : ∀ x : X, IsOpen {y : X | ∃ h : X ≃ₜ X, h x = y}

/-- A space has the homeomorphism fixed-point property if every autohomeomorphism has a fixed
point. -/
class HomeomorphismFixedPointProperty (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every autohomeomorphism fixes at least one point. -/
  out : ∀ h : X ≃ₜ X, ∃ x : X, h x = x

/-- A space is strongly locally homogeneous (SLH) if it has an open base of sets `U` on which
autohomeomorphisms supported in `U` act transitively. -/
class StronglyLocallyHomogeneousSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every point in an open set `W` has an open neighbourhood `U ⊆ W` on which supported
  autohomeomorphisms act transitively. -/
  out : ∀ x : X, ∀ W : Set X, IsOpen W → x ∈ W →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧
      ∀ a ∈ U, ∀ b ∈ U, ∃ h : X ≃ₜ X, h a = b ∧ ∀ z, z ∉ U → h z = z

/-! ### Basic characterisations -/

/-- A space has finitely many homeomorphism orbits iff a finite subset meets every orbit. -/
theorem finitelyManyOrbitsSpace_iff_exists_finite_set {X : Type u} [TopologicalSpace X] :
    FinitelyManyOrbitsSpace X ↔
      ∃ S : Set X, S.Finite ∧ ∀ x : X, ∃ s ∈ S, ∃ h : X ≃ₜ X, h s = x := by
  constructor
  · rintro ⟨hfin⟩
    classical
    have : Finite (Quotient (homeoOrbitSetoid X)) := hfin
    refine ⟨Set.range (fun q : Quotient (homeoOrbitSetoid X) ↦ q.out), Set.finite_range _, ?_⟩
    intro x
    refine ⟨(Quotient.mk (homeoOrbitSetoid X) x).out, ⟨Quotient.mk _ x, rfl⟩, ?_⟩
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (homeoOrbitSetoid X) x))
  · rintro ⟨S, hSfin, hScov⟩
    have : Finite S := hSfin.to_subtype
    refine ⟨Finite.of_surjective (fun s : S ↦ Quotient.mk (homeoOrbitSetoid X) s.val) ?_⟩
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨s, hs, h⟩ := hScov x
      exact ⟨⟨s, hs⟩, Quotient.sound h⟩

/-! ### Homeomorphism invariance -/

namespace Homeomorph

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Conjugation by a homeomorphism `e : X ≃ₜ Y` gives a bijection `(X ≃ₜ X) ≃ (Y ≃ₜ Y)`. -/
def conjEquiv (e : X ≃ₜ Y) : (X ≃ₜ X) ≃ (Y ≃ₜ Y) where
  toFun h := e.symm.trans (h.trans e)
  invFun k := e.trans (k.trans e.symm)
  left_inv h := by ext x; simp
  right_inv k := by ext y; simp

/-- Conjugation preserves composition of autohomeomorphisms. -/
theorem conjEquiv_trans (e : X ≃ₜ Y) (f g : X ≃ₜ X) :
    conjEquiv e (f.trans g) = (conjEquiv e f).trans (conjEquiv e g) := by
  ext y
  simp [conjEquiv]

/-- Conjugation preserves inverses of autohomeomorphisms. -/
theorem conjEquiv_symm (e : X ≃ₜ Y) (f : X ≃ₜ X) :
    conjEquiv e f.symm = (conjEquiv e f).symm := by
  ext y
  simp [conjEquiv]

/-- Conjugation by `e : X ≃ₜ Y` is continuous between compact-open topologies. -/
private theorem continuous_conjEquiv (e : X ≃ₜ Y) :
    let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
    let : TopologicalSpace (Y ≃ₜ Y) := compactOpenHomeoTopology Y
    Continuous (conjEquiv e) := by
  let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  let : TopologicalSpace (Y ≃ₜ Y) := compactOpenHomeoTopology Y
  rw [continuous_induced_rng]
  have h1 : Continuous (fun h : X ≃ₜ X ↦ h.asContinuousMap) := continuous_induced_dom
  have h2 : Continuous (fun f : C(X, X) ↦
      e.asContinuousMap.comp (f.comp e.symm.asContinuousMap)) :=
    (ContinuousMap.continuous_postcomp e.asContinuousMap).comp
      (ContinuousMap.continuous_precomp e.symm.asContinuousMap)
  convert h2.comp h1 using 1
  funext h
  ext y
  rfl

/-- `FiniteHomeomorphismGroup` is preserved by homeomorphisms. -/
theorem finiteHomeomorphismGroup_of_homeomorph (e : X ≃ₜ Y) [FiniteHomeomorphismGroup X] :
    FiniteHomeomorphismGroup Y :=
  ⟨@Finite.of_equiv _ _ FiniteHomeomorphismGroup.out (conjEquiv e)⟩

/-- `FiniteHomeomorphismGroup` is a topological invariant. -/
theorem finiteHomeomorphismGroup_iff (e : X ≃ₜ Y) :
    FiniteHomeomorphismGroup X ↔ FiniteHomeomorphismGroup Y :=
  ⟨fun _ ↦ finiteHomeomorphismGroup_of_homeomorph e,
   fun _ ↦ finiteHomeomorphismGroup_of_homeomorph e.symm⟩

/-- `CountableHomeomorphismGroup` is preserved by homeomorphisms. -/
theorem countableHomeomorphismGroup_of_homeomorph (e : X ≃ₜ Y) [CountableHomeomorphismGroup X] :
    CountableHomeomorphismGroup Y :=
  ⟨@Countable.of_equiv _ _ CountableHomeomorphismGroup.out (conjEquiv e)⟩

/-- `CountableHomeomorphismGroup` is a topological invariant. -/
theorem countableHomeomorphismGroup_iff (e : X ≃ₜ Y) :
    CountableHomeomorphismGroup X ↔ CountableHomeomorphismGroup Y :=
  ⟨fun _ ↦ countableHomeomorphismGroup_of_homeomorph e,
   fun _ ↦ countableHomeomorphismGroup_of_homeomorph e.symm⟩

/-- `AbelianHomeomorphismGroup` is preserved by homeomorphisms. -/
theorem abelianHomeomorphismGroup_of_homeomorph (e : X ≃ₜ Y) [AbelianHomeomorphismGroup X] :
    AbelianHomeomorphismGroup Y := by
  refine ⟨fun f g ↦ ?_⟩
  have h := AbelianHomeomorphismGroup.out ((conjEquiv e).symm f) ((conjEquiv e).symm g)
  have hc := congrArg (conjEquiv e) h
  simpa [conjEquiv_trans] using hc

/-- `AbelianHomeomorphismGroup` is a topological invariant. -/
theorem abelianHomeomorphismGroup_iff (e : X ≃ₜ Y) :
    AbelianHomeomorphismGroup X ↔ AbelianHomeomorphismGroup Y :=
  ⟨fun _ ↦ abelianHomeomorphismGroup_of_homeomorph e,
   fun _ ↦ abelianHomeomorphismGroup_of_homeomorph e.symm⟩

/-- `TorsionHomeomorphismGroup` is preserved by homeomorphisms. -/
theorem torsionHomeomorphismGroup_of_homeomorph (e : X ≃ₜ Y) [TorsionHomeomorphismGroup X] :
    TorsionHomeomorphismGroup Y := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out ((conjEquiv e).symm f)
  refine ⟨n, hn, ?_⟩
  have hsemi : Function.Semiconj (e : X → Y) (((conjEquiv e).symm f) : X → X) (f : Y → Y) := by
    intro x
    simp [conjEquiv]
  funext y
  have h1 := hsemi.iterate_right n (e.symm y)
  have h2 : (((conjEquiv e).symm f : X → X)^[n] (e.symm y)) = e.symm y := by
    simpa using congrFun hiter (e.symm y)
  rw [h2, e.apply_symm_apply] at h1
  exact h1.symm

/-- `TorsionHomeomorphismGroup` is a topological invariant. -/
theorem torsionHomeomorphismGroup_iff (e : X ≃ₜ Y) :
    TorsionHomeomorphismGroup X ↔ TorsionHomeomorphismGroup Y :=
  ⟨fun _ ↦ torsionHomeomorphismGroup_of_homeomorph e,
   fun _ ↦ torsionHomeomorphismGroup_of_homeomorph e.symm⟩

/-- `CompactOpenHomeoGroup` is preserved by homeomorphisms. -/
theorem compactOpenHomeoGroup_of_homeomorph (e : X ≃ₜ Y) [CompactOpenHomeoGroup X] :
    CompactOpenHomeoGroup Y := by
  let : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  let : TopologicalSpace (Y ≃ₜ Y) := compactOpenHomeoTopology Y
  have hce : Continuous (conjEquiv e) := continuous_conjEquiv e
  have hces : Continuous (conjEquiv e.symm) := continuous_conjEquiv e.symm
  refine ⟨?_, ?_⟩
  · have hcomp : Continuous (fun p : (Y ≃ₜ Y) × (Y ≃ₜ Y) ↦
        conjEquiv e ((conjEquiv e.symm p.1).trans (conjEquiv e.symm p.2))) :=
      hce.comp (CompactOpenHomeoGroup.continuous_comp.comp (hces.prodMap hces))
    convert hcomp using 1
    funext ⟨f, g⟩
    ext y
    simp [conjEquiv]
  · have hsymm : Continuous (fun f : Y ≃ₜ Y ↦ conjEquiv e (conjEquiv e.symm f).symm) :=
      hce.comp (CompactOpenHomeoGroup.continuous_symm.comp hces)
    convert hsymm using 1
    funext f
    ext y
    simp [conjEquiv]

/-- `CompactOpenHomeoGroup` is a topological invariant. -/
theorem compactOpenHomeoGroup_iff (e : X ≃ₜ Y) :
    CompactOpenHomeoGroup X ↔ CompactOpenHomeoGroup Y :=
  ⟨fun _ ↦ compactOpenHomeoGroup_of_homeomorph e,
   fun _ ↦ compactOpenHomeoGroup_of_homeomorph e.symm⟩

/-- `StronglyTwoHomogeneousSpace` is preserved by homeomorphisms. -/
theorem stronglyTwoHomogeneousSpace_of_homeomorph (e : X ≃ₜ Y) [StronglyTwoHomogeneousSpace X] :
    StronglyTwoHomogeneousSpace Y := by
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩
  obtain ⟨h, h1, h2⟩ := StronglyTwoHomogeneousSpace.out
    (e.symm x₁) (e.symm x₂) (e.symm y₁) (e.symm y₂)
    (fun heq ↦ hx (e.symm.injective heq)) (fun heq ↦ hy (e.symm.injective heq))
  refine ⟨conjEquiv e h, ?_, ?_⟩ <;> simp [conjEquiv, h1, h2]

/-- `StronglyTwoHomogeneousSpace` is a topological invariant. -/
theorem stronglyTwoHomogeneousSpace_iff (e : X ≃ₜ Y) :
    StronglyTwoHomogeneousSpace X ↔ StronglyTwoHomogeneousSpace Y :=
  ⟨fun _ ↦ stronglyTwoHomogeneousSpace_of_homeomorph e,
   fun _ ↦ stronglyTwoHomogeneousSpace_of_homeomorph e.symm⟩

/-- `UniquelyHomogeneousSpace` is preserved by homeomorphisms. -/
theorem uniquelyHomogeneousSpace_of_homeomorph (e : X ≃ₜ Y) [UniquelyHomogeneousSpace X] :
    UniquelyHomogeneousSpace Y := by
  refine ⟨fun y₁ y₂ ↦ ?_⟩
  obtain ⟨h, hh, huniq⟩ := UniquelyHomogeneousSpace.out (e.symm y₁) (e.symm y₂)
  refine ⟨conjEquiv e h, by simp [conjEquiv, hh], fun k hk ↦ ?_⟩
  have h1 : (conjEquiv e).symm k = h := huniq ((conjEquiv e).symm k) (by simp [conjEquiv, hk])
  calc
    k = conjEquiv e ((conjEquiv e).symm k) := ((conjEquiv e).apply_symm_apply k).symm
    _ = conjEquiv e h := congrArg (conjEquiv e) h1

/-- `UniquelyHomogeneousSpace` is a topological invariant. -/
theorem uniquelyHomogeneousSpace_iff (e : X ≃ₜ Y) :
    UniquelyHomogeneousSpace X ↔ UniquelyHomogeneousSpace Y :=
  ⟨fun _ ↦ uniquelyHomogeneousSpace_of_homeomorph e,
   fun _ ↦ uniquelyHomogeneousSpace_of_homeomorph e.symm⟩

/-- `FinitelyManyOrbitsSpace` is preserved by homeomorphisms. -/
theorem finitelyManyOrbitsSpace_of_homeomorph (e : X ≃ₜ Y) [FinitelyManyOrbitsSpace X] :
    FinitelyManyOrbitsSpace Y := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set] at *
  obtain ⟨S, hSfin, hScov⟩ := ‹_›
  refine ⟨e '' S, hSfin.image e, fun y ↦ ?_⟩
  obtain ⟨s, hs, h, hh⟩ := hScov (e.symm y)
  refine ⟨e s, ⟨s, hs, rfl⟩, conjEquiv e h, ?_⟩
  simp [conjEquiv, hh]

/-- `FinitelyManyOrbitsSpace` is a topological invariant. -/
theorem finitelyManyOrbitsSpace_iff (e : X ≃ₜ Y) :
    FinitelyManyOrbitsSpace X ↔ FinitelyManyOrbitsSpace Y :=
  ⟨fun _ ↦ finitelyManyOrbitsSpace_of_homeomorph e,
   fun _ ↦ finitelyManyOrbitsSpace_of_homeomorph e.symm⟩

/-- `OpenOrbitsSpace` is preserved by homeomorphisms. -/
theorem openOrbitsSpace_of_homeomorph (e : X ≃ₜ Y) [OpenOrbitsSpace X] :
    OpenOrbitsSpace Y := by
  refine ⟨fun y ↦ ?_⟩
  have hopen : IsOpen {x : X | ∃ h : X ≃ₜ X, h (e.symm y) = x} :=
    OpenOrbitsSpace.out (e.symm y)
  have heq : {z : Y | ∃ k : Y ≃ₜ Y, k y = z} =
      e.symm ⁻¹' {x : X | ∃ h : X ≃ₜ X, h (e.symm y) = x} := by
    ext z
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨(conjEquiv e).symm k, by simp [conjEquiv, hk]⟩
    · rintro ⟨h, hh⟩
      exact ⟨conjEquiv e h, by simp [conjEquiv, hh]⟩
  rw [heq]
  exact hopen.preimage e.symm.continuous

/-- `OpenOrbitsSpace` is a topological invariant. -/
theorem openOrbitsSpace_iff (e : X ≃ₜ Y) :
    OpenOrbitsSpace X ↔ OpenOrbitsSpace Y :=
  ⟨fun _ ↦ openOrbitsSpace_of_homeomorph e,
   fun _ ↦ openOrbitsSpace_of_homeomorph e.symm⟩

/-- `HomeomorphismFixedPointProperty` is preserved by homeomorphisms. -/
theorem homeomorphismFixedPointProperty_of_homeomorph (e : X ≃ₜ Y)
    [HomeomorphismFixedPointProperty X] :
    HomeomorphismFixedPointProperty Y := by
  refine ⟨fun k ↦ ?_⟩
  obtain ⟨x, hx⟩ := HomeomorphismFixedPointProperty.out ((conjEquiv e).symm k)
  refine ⟨e x, ?_⟩
  have h1 : e (e.symm (k (e x))) = e x := congrArg e hx
  simpa using h1

/-- `HomeomorphismFixedPointProperty` is a topological invariant. -/
theorem homeomorphismFixedPointProperty_iff (e : X ≃ₜ Y) :
    HomeomorphismFixedPointProperty X ↔ HomeomorphismFixedPointProperty Y :=
  ⟨fun _ ↦ homeomorphismFixedPointProperty_of_homeomorph e,
   fun _ ↦ homeomorphismFixedPointProperty_of_homeomorph e.symm⟩

/-- `StronglyLocallyHomogeneousSpace` is preserved by homeomorphisms. -/
theorem stronglyLocallyHomogeneousSpace_of_homeomorph (e : X ≃ₜ Y)
    [StronglyLocallyHomogeneousSpace X] :
    StronglyLocallyHomogeneousSpace Y := by
  refine ⟨fun y W hWo hyW ↦ ?_⟩
  obtain ⟨U, hUo, hyU, hUW, hU⟩ :=
    StronglyLocallyHomogeneousSpace.out (e.symm y) (e ⁻¹' W) (hWo.preimage e.continuous)
      (by simpa using hyW)
  refine ⟨e.symm ⁻¹' U, hUo.preimage e.symm.continuous, hyU, ?_, ?_⟩
  · intro z hz
    have h1 := hUW hz
    simpa using h1
  · intro a ha b hb
    obtain ⟨h, hab, hfix⟩ := hU (e.symm a) ha (e.symm b) hb
    refine ⟨conjEquiv e h, by simp [conjEquiv, hab], fun z hz ↦ ?_⟩
    have h1 : h (e.symm z) = e.symm z := hfix (e.symm z) hz
    simp [conjEquiv, h1]

/-- `StronglyLocallyHomogeneousSpace` is a topological invariant. -/
theorem stronglyLocallyHomogeneousSpace_iff (e : X ≃ₜ Y) :
    StronglyLocallyHomogeneousSpace X ↔ StronglyLocallyHomogeneousSpace Y :=
  ⟨fun _ ↦ stronglyLocallyHomogeneousSpace_of_homeomorph e,
   fun _ ↦ stronglyLocallyHomogeneousSpace_of_homeomorph e.symm⟩

end Homeomorph

end TopologyByExample
