/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Realization
public import LeanPool.WhiteheadAsphericity.CyclicTowers.Indicability
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TopologyImports

/-!
# The direct theorem, finite presentation tests and transfer along coverings

The map statement here concerns all maps from finite connected CW complexes
of dimension at most two with no infinite cyclic quotient of the fundamental
group. The test uses no tower factorizations. A separate theorem below reduces
the characterization of the kernel to the lifted subcomplex.
-/

@[expose] public section

open Topology CyclicTowers.Topology
open scoped Topology.Homotopy
namespace WhiteheadDirect
universe u

/-- A homotopy equivalence identifies the fundamental groups at corresponding points. -/
theorem equiv_no_cyclic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X)
    (hx : ¬ MapsOntoZ (FundamentalGroup X x)) :
    ¬ MapsOntoZ (FundamentalGroup Y (e x)) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let φ : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
    E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)
  rintro ⟨χ,hχ⟩
  exact hx ⟨χ.comp φ.toMonoidHom,hχ.comp φ.surjective⟩

/-- The finite-source hypothesis excludes infinite cyclic quotients. -/
def NullMaps (B : Stage.{u}) : Prop :=
  ∀ (P : Stage.{u}), CWComplex.Finite P.carrier → ConnectedSpace P.carrier →
    ∀ a : P.carrier, ¬ MapsOntoZ (FundamentalGroup P.carrier a) →
    ∀ f : C(P.carrier, B.carrier), f.Nullhomotopic

/-- The main map assertion in the direct argument. -/
def DirectTheorem : Prop :=
  ∀ B : Stage.{u}, IsSubcomplexOfContractible B → NullMaps B

theorem DirectTheorem.subcomplex (h : DirectTheorem.{u}) {E : Type u}
    [TopologicalSpace E] [T2Space E] [CWComplex (Set.univ : Set E)]
    [ContractibleSpace E] (hd : DimLETwo (Set.univ : Set E))
    (S : CWComplex.Subcomplex (Set.univ : Set E)) : NullMaps (subspaceStage hd S) :=
  h _ ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, hd, S, rfl⟩

/-- It suffices to realize homomorphisms from balanced presentations whose
rational exponent matrices are invertible. No injectivity of the realization
on fundamental groups is required. -/
def BalancedTests (B : Stage.{u}) : Prop :=
  ∀ (x : B.carrier) (X : Type), Finite X → ∀ r : X → FreeGroup X,
    Function.Bijective (CyclicTowers.Presentation.boundary ℚ r) →
    ∀ φ : CyclicTowers.Presentation.Old r →* FundamentalGroup B.carrier x,
    ∃ (P : Stage.{u}) (_ : CWComplex.Finite P.carrier) (_ : ConnectedSpace P.carrier)
      (a : P.carrier) (f : C(P.carrier, B.carrier)) (h : f a = x)
      (e : CyclicTowers.Presentation.Old r →* FundamentalGroup P.carrier a),
      Function.Surjective e ∧ (FundamentalGroup.mapOfEq f h).comp e = φ

theorem balancedTests_of_realizations {B : Stage}
    (h : CyclicTowers.Indicability.RealizesPresentations B) : BalancedTests B :=
  fun x X hf r _ => h x X hf r

/-- Realizing only balanced tests suffices, via selection of a finite basis of
relations and vanishing of the induced homomorphism of a free nullhomotopy. -/
theorem NullMaps.locallyIndicable_of_tests {B : Stage} (h : NullMaps B)
    (hr : BalancedTests B) (x : B.carrier) :
    LocallyIndicable (FundamentalGroup B.carrier x) := by
  apply CyclicTowers.Indicability.locally_indicable
  intro X hf r hb φ
  obtain ⟨P, hP, hc, a, f, ha, e, hs, he⟩ := hr x X hf r hb φ
  have hn : ¬ MapsOntoZ (FundamentalGroup P.carrier a) := by
    rintro ⟨q, hq⟩
    exact CyclicTowers.Indicability.presentation_not_onto r hb.2
      ⟨q.comp e, hq.comp hs⟩
  have hnull := h P hP hc a hn f
  rw [← he]
  exact MonoidHom.ext fun g => fundamentalGroup_mapOfEq_eq_one hnull ha (e g)

theorem NullMaps.locallyIndicable {B : Stage} (h : NullMaps B)
    (hr : CyclicTowers.Indicability.RealizesPresentations B) (x : B.carrier) :
    LocallyIndicable (FundamentalGroup B.carrier x) :=
  h.locallyIndicable_of_tests (balancedTests_of_realizations hr) x

open OAI.EilenbergGanea.CWCover

/-- Realize a pullback along a subcomplex as an actual subcomplex of a
contractible two-complex by constructing the lifted CW structure. -/
theorem lifted_subcomplex {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
    [CWComplex (Set.univ : Set X)] [T2Space X] {p : E → X} (hp : IsCoveringMap p)
    [ContractibleSpace E] (hd : DimLETwo (Set.univ : Set X))
    (S : CWComplex.Subcomplex (Set.univ : Set X))
    (P : ∀ (Y : Type u), [TopologicalSpace Y] → Prop)
    (sub : ∀ B : Stage.{u}, IsSubcomplexOfContractible B → P B.carrier) :
    P (p ⁻¹' (S : Set X) : Set E) := by
  let : T2Space E := t2Space hp
  let := cwComplex hp
  have he : DimLETwo (Set.univ : Set E) := cwComplex_dimension_le hp 2 hd
  let T := liftedSubcomplex hp S
  exact sub (subspaceStage he T)
    ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, he, T, rfl⟩

/-- The kernel assertion is independent of the passage from vanishing of
the second homotopy group to the vanishing of all higher groups. -/
theorem DirectTheorem.kernel (h : DirectTheorem.{u})
    {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
    [CWComplex (Set.univ : Set X)] [T2Space X] {p : E → X} (hp : IsCoveringMap p)
    (hs : Function.Surjective p) [ContractibleSpace E] (hd : DimLETwo (Set.univ : Set X))
    (S : CWComplex.Subcomplex (Set.univ : Set X))
    (hr : ∀ B : Stage.{u}, IsSubcomplexOfContractible B → BalancedTests B) (x : (S : Set X)) :
    LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker := by
  let P := fun (Y : Type u) [TopologicalSpace Y] => ∀ y : Y, LocallyIndicable (FundamentalGroup Y y)
  have hi := lifted_subcomplex hp hd S P fun B hB =>
    (h B hB).locallyIndicable_of_tests (hr B hB)
  obtain ⟨x, hx⟩ := x
  obtain ⟨e, rfl⟩ := hs x
  exact locallyIndicable_kernel hp S ⟨e, hx⟩ (hi ⟨e, hx⟩)

end WhiteheadDirect
