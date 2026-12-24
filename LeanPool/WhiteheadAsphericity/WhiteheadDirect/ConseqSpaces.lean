/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqTest
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Consequences

/-!
# Local indicability from presentation spaces alone

A putative character on the fundamental group of a presentation space
vanishes on all edges by rational independence. The corresponding covering
admits a section on the bouquet. Sections extend across 2-cells because
their boundary circles are connected. This removes any need to assume
that the edge loops generate the fundamental group.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology CyclicTowers.Presentation
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Topology.Homotopy
noncomputable section
namespace WhiteheadDirect
universe u

namespace Rose

/-- Only geometric realizations are required. No hypothesis about the
fundamental group of any realization or about the maps out of it occurs. -/
def Spaces : Prop :=
  ∀ (L : Type), Finite L → ∀ r : L → FreeGroup L, Function.Bijective (boundary ℚ r) →
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CWComplex (Set.univ : Set X)) (a : Attachment X L 2),
    Nonempty (Marking a r) ∧ CWComplex.Finite (Set.univ : Set X) ∧
      DimLETwo (Set.univ : Set X) ∧ ConnectedSpace X

variable {X E J L : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {a : Attachment X J 2} {r : J → FreeGroup L}

/-- A section over the lower skeleton extends across an arbitrary family of
2-cells. The covering may have arbitrarily many sheets. -/
theorem extend_section (a : Attachment X J 2) {p : E → X} (hp : IsCoveringMap p)
    (s : C(a.lower, E)) (hs : ∀ z : a.lower, p (s z) = z.val) :
    ∃ g : C(X,E), ∀ x, p (g x) = x := by
  let := TwoSphere.rim_connected
  let b₀ : TwoSphere.Rim := ⟨1,by simp [TwoSphere.Rim]⟩
  have lift (j : J) : ∃ d : C(Disk 2,E), d (TwoSphere.rimMap b₀) = s (Cells.attach a j b₀) ∧
      p ∘ d = a.chart j :=
    (OAI.EilenbergGanea.CoverTopology.existsUnique_lift_contractible hp
      (a.chart j) (TwoSphere.rimMap b₀) (s (Cells.attach a j b₀)) (hs _)).exists
  choose d base proj using lift
  have side (j : J) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      d j z = s ⟨a.chart j z,a.boundary j z hz⟩ := by
    have hh : d j ∘ TwoSphere.rimMap = s ∘ Cells.attach a j :=
      hp.eq_of_comp_eq ((d j).continuous.comp TwoSphere.rimMap.continuous)
        (s.continuous.comp (Cells.attach a j).continuous)
        (funext fun b => (congrFun (proj j) (TwoSphere.rimMap b)).trans
          (hs (Cells.attach a j b)).symm) b₀ (base j)
    exact congrFun hh ⟨z.val,by rw [TwoSphere.Rim,mem_sphere,dist_zero_right]; exact hz⟩
  obtain ⟨g,hl,hd⟩ := Cells.glue a s d side
  refine ⟨g,?_⟩
  intro x
  obtain ⟨w,rfl⟩ := a.quotient.surjective x
  rcases w with z | ⟨j,z⟩
  · exact (congrArg p (hl z)).trans (hs z)
  · exact (congrArg p (hd j z)).trans (congrFun (proj j) z)

/-- The character has zero integral weight on each oriented edge. -/
theorem Marking.edge_zero (m : Marking a r) (hb : Function.Surjective (boundary ℚ r))
    (χ : FundamentalGroup X m.pt.val →* Multiplicative ℤ) (l : L) :
    (χ (cls ((m.b.edge l).map (incl a.lower).continuous))).toAdd = 0 := by
  let ψ := χ.comp m.generators
  let c (l : L) := (ψ (FreeGroup.of l)).toAdd
  have hh : weight c = ψ := FreeGroup.ext_hom _ _ fun i => by rw [weight_of]; rfl
  have hv (j : J) : weight c (r j) = 1 := by
    rw [hh]
    exact (congrArg χ (m.relator j)).trans (map_one χ)
  have span := LinearMap.range_eq_top.mpr hb
  rw [boundary,Finsupp.range_linearCombination] at span
  have h := weight_vanishes_of_span r span c hv l
  have hg : m.generators (FreeGroup.of l) = cls ((m.b.edge l).map (incl a.lower).continuous) :=
    congrArg (FundamentalGroup.map (incl a.lower) m.pt)
      (FreeGroup.lift_apply_of (f := fun l => cls (m.b.edge l)) (x := l))
  exact (congrArg (fun z => (χ z).toAdd) hg.symm).trans h

open CharacterCover in
theorem Marking.no_epi [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (good : GoodNeighborhoods X) (m : Marking a r) (hb : Function.Surjective (boundary ℚ r)) :
    ¬ MapsOntoZ (FundamentalGroup X m.pt.val) := by
  rintro ⟨χ,hχ⟩
  let w := CharacterCover.weight χ
  let z₀ : Point w := ⟨m.pt.val,0⟩
  let p := proj w
  have hp : CyclicCover p := cyclic χ good hχ
  let γ (l : L) := (m.b.edge l).map (incl a.lower).continuous
  have hγ (l : L) : w.val (γ l) = 0 :=
    (weight_loop χ (γ l)).trans (m.edge_zero hb χ l)
  have last (l : L) : z₀ = ⟨m.pt.val,0 + w.val (γ l)⟩ :=
    Point.ext rfl (by rw [hγ,add_zero])
  let up (l : L) : Path z₀ z₀ := (lift w (γ l) 0).cast rfl (last l)
  obtain ⟨s,h0,hs⟩ := m.b.glue z₀ up
  have section_graph (z : a.lower) : p (s z) = z.val := by
    obtain ⟨q,rfl⟩ := m.b.quotient.surjective z
    rcases q with _ | ⟨l,t⟩
    · exact congrArg p h0
    · exact congrArg p (hs l t)
  obtain ⟨g,hg⟩ := extend_section a hp.1 s section_graph
  exact hp.no_section g hg

end Rose

theorem NullMaps.univ {B : Stage.{u}} (h : NullMaps B) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) [CWComplex.Finite (Set.univ : Set X)]
    [ConnectedSpace X] (x : X) (hn : ¬ MapsOntoZ (FundamentalGroup X x))
    (f : C(X, B.carrier)) : f.Nullhomotopic := by
  let P : Stage := { ambient := X, carrier := Set.univ, dim := hd }
  let e := Homeomorph.Set.univ X
  let fwd : C(P.carrier,X) := ⟨e, e.continuous⟩
  let rev : C(X,P.carrier) := ⟨e.symm, e.symm.continuous⟩
  have hz := equiv_no_cyclic e.symm.toHomotopyEquiv x hn
  have hu := h P (inferInstanceAs (CWComplex.Finite (Set.univ : Set X)))
    (e.symm.surjective.connectedSpace e.symm.continuous) (e.symm x) hz (f.comp fwd)
  exact hu.comp_left rev

theorem NullMaps.locallyIndicable_of_spaces {B : Stage.{u}} (h : NullMaps B)
    (hr : Rose.Spaces.{u}) (x : B.carrier) : LocallyIndicable (FundamentalGroup B.carrier x) := by
  apply CyclicTowers.Indicability.locally_indicable
  intro L hL r hb φ
  obtain ⟨X, _, _, _, a, ⟨m⟩, hf, hd, hc⟩ := hr L hL r hb
  let (n : ℕ) : LocallyPathConnectedSpace (Disk n) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).locallyPathConnectedSpace _
  let : LocallyPathConnectedSpace X := (characteristicSum_quotient (X :=
    X)).locallyPathConnectedSpace
  let : PathConnectedSpace X := .of_locallyPathConnectedSpace
  let S := CWComplex.skeletonLT (Set.univ : Set X) (↑(2 : ℕ))
  have good : GoodNeighborhoods X :=
    (NullNeighborhoods.attachment (actualAttachment 2 hd) (subspaceStage hd
      S).nullNeighborhoods).good
  obtain ⟨f,he,hf'⟩ := m.extend x φ
  have hn := h.univ hd m.pt.val (m.no_epi good hb.2) f
  apply MonoidHom.ext
  intro z
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective _ z
  exact (DFunLike.congr_fun hf' w).symm.trans
    (fundamentalGroup_mapOfEq_eq_one hn he (m.generators w))

theorem DirectTheorem.whitehead_of_spaces (h : DirectTheorem.{u}) {X : Type u}
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (hX : Aspherical X)
    (S : CWComplex.Subcomplex (Set.univ : Set X)) (hr : Rose.Spaces.{u}) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker := by
  refine ⟨h.aspherical_subcomplex hd hX S, ?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨E, _, p, hp, hc, e, rfl⟩ := pointed_cover hd x (hX x 0)
  let P := fun (Y : Type u) [TopologicalSpace Y] => ∀ y : Y, LocallyIndicable (FundamentalGroup Y y)
  have hi := lifted_subcomplex hp hd S P fun B hB =>
    (h B hB).locallyIndicable_of_spaces hr
  exact locallyIndicable_kernel hp S ⟨e, hx⟩ (hi ⟨e, hx⟩)

end WhiteheadDirect
