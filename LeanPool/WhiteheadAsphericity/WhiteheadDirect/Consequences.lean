/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCells
public import LeanPool.WhiteheadAsphericity.CyclicTowers.CWLocal
import TauCeti.AlgebraicTopology.UniversalCover.Covering

/-!
# Consequences of the direct finite-source map theorem

The cubical second homotopy group requires only the map assertion.
The general kernel theorem uses only realization of balanced presentations.
The promotion to all higher homotopy groups uses a pointed covering
and an explicit extension of a contraction over the lifted cells.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open scoped Topology.Homotopy
namespace WhiteheadDirect
universe u

/-- Apply the finite-source theorem to the actual two-cell sphere. -/
theorem DirectTheorem.subcomplex_piTwo (h : DirectTheorem.{u}) {E : Type u}
    [TopologicalSpace E] [T2Space E] [CWComplex (Set.univ : Set E)]
    [ContractibleSpace E] (hd : DimLETwo (Set.univ : Set E))
    (S : CWComplex.Subcomplex (Set.univ : Set E)) (x : (S : Set E)) :
    Subsingleton (π_ 2 (S : Set E) x) :=
  (h.subcomplex hd S).piTwo x

/-- The second homotopy assertion for a subcomplex of any two-complex
with a surjective contractible covering. No CW structure upstairs, group
realization theorem or higher homotopy input is used. -/
theorem DirectTheorem.piTwo (h : DirectTheorem.{u}) {X E : Type u}
    [TopologicalSpace X] [TopologicalSpace E] [CWComplex (Set.univ : Set X)]
    [T2Space X] {p : E → X} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    [ContractibleSpace E] (hd : DimLETwo (Set.univ : Set X))
    (S : CWComplex.Subcomplex (Set.univ : Set X)) (x : (S : Set X)) :
    Subsingleton (π_ 2 (S : Set X) x) := by
  let P := fun (Y : Type u) [TopologicalSpace Y] => ∀ y : Y, Subsingleton (π_ 2 Y y)
  have ht := lifted_subcomplex hp hd S P fun B hB => (h B hB).piTwo
  obtain ⟨x, hx⟩ := x
  obtain ⟨e, rfl⟩ := hs x
  let a : p ⁻¹' (S : Set X) := ⟨e, hx⟩
  let := ht a
  exact (coveringEquiv (hp.restrictPreimage (S : Set X)) 0 a).surjective.subsingleton

open OAI.EilenbergGanea.CWCover

/-- In a connected CW two-complex triviality of the first two homotopy
groups at a single point suffices. No finiteness hypothesis is necessary. -/
theorem contractible_stage (A : Stage.{u}) (hc : ConnectedSpace A.carrier)
    (x : A.carrier) (h1 : Subsingleton (FundamentalGroup A.carrier x))
    (h2 : Subsingleton (π_ 2 A.carrier x)) : ContractibleSpace A.carrier := by
  let := A.localPathConnected
  let : PathConnectedSpace A.carrier := .of_locallyPathConnectedSpace
  let := A.internal
  exact Cells.contractible A.dim x HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton h2

/-- A pointed contractible cover of the component of a point with trivial
second homotopy group. Outside that component the fibers are empty. -/
theorem pointed_cover {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] (hd : DimLETwo (Set.univ : Set X)) (x : X)
    (h2 : Subsingleton (π_ 2 X x)) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (_ : IsCoveringMap p)
      (_ : ContractibleSpace E) (e : E), p e = x := by
  let A : Stage := { ambient := X, carrier := univ, dim := hd }
  let y : A.carrier := ⟨x, trivial⟩
  let : LocallyPathConnectedSpace A.carrier := A.localPathConnected
  let : TauCeti.SemilocallySimplyConnectedSpace A.carrier :=
    ⟨fun z => by
      obtain ⟨U, hU, hz, _, homotopic⟩ := A.goodNeighborhoods z
      refine semilocallySimplyConnectedAt_iff.mpr ⟨U, hU, hz, fun γ hγ => ?_⟩
      apply homotopic γ (Path.refl z) hγ
      rintro _ ⟨_, rfl⟩
      exact hz⟩
  let E := TauCeti.UniversalCover y
  let e : E := TauCeti.UniversalCover.basepointLift y
  let p : E → X := Homeomorph.Set.univ X ∘ TauCeti.UniversalCover.proj
  have hp : IsCoveringMap p :=
    (TauCeti.UniversalCover.isCoveringMap y).homeomorph_comp (Homeomorph.Set.univ X)
  let : SimplyConnectedSpace E := TauCeti.UniversalCover.simplyConnectedSpace y
  let : T2Space E := t2Space hp
  let := cwComplex hp
  have he : DimLETwo (Set.univ : Set E) := cwComplex_dimension_le hp 2 hd
  have hpe : p e = x :=
    congrArg (Homeomorph.Set.univ X : A.carrier → X) (TauCeti.UniversalCover.proj_basepointLift y)
  let : Subsingleton (π_ (0+2) X (p e)) := by rw [hpe]; exact h2
  have hu : Subsingleton (π_ 2 E e) := (coveringEquiv hp 0 e).injective.subsingleton
  have hc : ContractibleSpace E :=
    Cells.contractible he e HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton hu
  exact ⟨E, inferInstance, p, hp, hc, e, hpe⟩

/-- In dimension at most two, vanishing of the second homotopy group at
every base point implies asphericity. -/
def TwoDimensionalWhitehead : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [CWComplex (Set.univ : Set Y)],
    DimLETwo (Set.univ : Set Y) → (∀ y : Y, Subsingleton (π_ 2 Y y)) → Aspherical Y

theorem twoDimensionalWhitehead : TwoDimensionalWhitehead.{u} := by
  intro X _ _ _ hd h2 x n
  obtain ⟨E, _, p, hp, hc, e, he⟩ := pointed_cover hd x (h2 x)
  let : Subsingleton (π_ (n+2) E e) := homotopyGroup_subsingleton_of_contractible e
  have hh : Subsingleton (π_ (n+2) X (p e)) := (coveringEquiv hp n e).surjective.subsingleton
  rwa [he] at hh

theorem NullMaps.aspherical {B : Stage.{u}} (h : NullMaps B) : Aspherical B.carrier := by
  let := B.internal
  exact twoDimensionalWhitehead B.carrier B.dim h.piTwo

/-- The two conclusions for any genuine subcomplex of a contractible
two-complex, without a connectivity assumption on that subcomplex. -/
theorem DirectTheorem.subcomplex_conclusion (h : DirectTheorem.{u}) {E : Type u}
    [TopologicalSpace E] [T2Space E] [CWComplex (Set.univ : Set E)]
    [ContractibleSpace E] (hd : DimLETwo (Set.univ : Set E))
    (S : CWComplex.Subcomplex (Set.univ : Set E))
    (hr : BalancedTests (subspaceStage hd S)) :
    Aspherical (S : Set E) ∧ ∀ x : (S : Set E), LocallyIndicable (FundamentalGroup (S : Set E) x) :=
  ⟨(h.subcomplex hd S).aspherical, (h.subcomplex hd S).locallyIndicable_of_tests hr⟩

/-- Transfer to subcomplexes of a base with a contractible covering. The
second conclusion concerns the kernel of the actual inclusion homomorphism. -/
theorem whitehead_of_covering {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
    [CWComplex (Set.univ : Set X)] [T2Space X] {p : E → X} (hp : IsCoveringMap p)
    (hs : Function.Surjective p) [ContractibleSpace E] (hd : DimLETwo (Set.univ : Set X))
    (S : CWComplex.Subcomplex (Set.univ : Set X)) (h : DirectTheorem.{u})
    (hr : ∀ B : Stage.{u}, IsSubcomplexOfContractible B → BalancedTests B) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker := by
  have ha := lifted_subcomplex hp hd S (fun Y [TopologicalSpace Y] => Aspherical Y)
    fun B hB => (h B hB).aspherical
  have hu : Function.Surjective ((S : Set X).restrictPreimage p) := by
    rintro ⟨x,hx⟩
    obtain ⟨e,rfl⟩ := hs x
    exact ⟨⟨e,hx⟩,rfl⟩
  exact ⟨aspherical_of_covering (hp.restrictPreimage (S : Set X)) hu ha,
    h.kernel hp hs hd S hr⟩

/-- The asphericity assertion for an arbitrary aspherical base. The
projection only needs to reach the given point. -/
theorem DirectTheorem.aspherical_subcomplex (h : DirectTheorem.{u}) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) : Aspherical (S : Set X) := by
  rintro ⟨x,hx⟩ n
  obtain ⟨E, _, p, hp, hc, e, rfl⟩ := pointed_cover hd x (hX x 0)
  have ha := lifted_subcomplex hp hd S (fun Y [TopologicalSpace Y] => Aspherical Y)
    fun B hB => (h B hB).aspherical
  let a : p ⁻¹' (S : Set X) := ⟨e, hx⟩
  let := ha a n
  exact (coveringEquiv (hp.restrictPreimage (S : Set X)) n a).surjective.subsingleton

/-- Both conclusions for an aspherical ambient complex.
The base and subcomplex can each have many components. -/
theorem DirectTheorem.whitehead_aspherical (h : DirectTheorem.{u}) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X))
    (hr : ∀ B : Stage.{u}, IsSubcomplexOfContractible B → BalancedTests B) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker := by
  refine ⟨h.aspherical_subcomplex hd hX S, ?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨E, _, p, hp, hc, e, rfl⟩ := pointed_cover hd x (hX x 0)
  let P := fun (Y : Type u) [TopologicalSpace Y] => ∀ y : Y, LocallyIndicable (FundamentalGroup Y y)
  have hi := lifted_subcomplex hp hd S P fun B hB =>
    (h B hB).locallyIndicable_of_tests (hr B hB)
  exact locallyIndicable_kernel hp S ⟨e, hx⟩ (hi ⟨e, hx⟩)

end WhiteheadDirect
