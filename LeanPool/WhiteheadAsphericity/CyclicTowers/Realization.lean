/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Lifting
public import LeanPool.WhiteheadAsphericity.CyclicTowers.LiftedCW

/-! A topological realization of an integer character admits the lifted CW
structure required by the finite-image argument. -/

@[expose] public section

open Set Metric Topology
noncomputable section
namespace CyclicTowers.Topology
universe u

namespace Stage

variable {A : Stage.{u}} {n : ℕ}

/-- Evaluate the coordinate chart associated to a cell of the stage. -/
def chart (A : Stage) {n : ℕ} (i : RelCWComplex.cell A.carrier n) (z : Fin n → ℝ) :
    A.carrier := by
  classical
  exact if h : RelCWComplex.map n i z ∈ A.carrier then ⟨_,h⟩
    else ⟨_, RelCWComplex.openCell_subset_complex n i (RelCWComplex.map_zero_mem_openCell n i)⟩

lemma chart_val (i : RelCWComplex.cell A.carrier n) {z : Fin n → ℝ}
    (hz : z ∈ closedBall 0 1) : (A.chart i z).val = RelCWComplex.map n i z := by
  have hh := RelCWComplex.closedCell_subset_complex n i ⟨z,hz,rfl⟩
  simp [chart,hh]

/-- The characteristic map of a cell with image restricted to the stage. -/
def internalMap (A : Stage) {n : ℕ} (i : RelCWComplex.cell A.carrier n) :
    PartialEquiv (Fin n → ℝ) A.carrier where
  toFun := A.chart i
  invFun x := (RelCWComplex.map n i).symm x.val
  source := ball 0 1
  target := A.cell i
  map_source' := by
    intro z hz
    exact ⟨z,hz,(chart_val i (ball_subset_closedBall hz)).symm⟩
  map_target' := by
    rintro x ⟨z,hz,he⟩
    rw [← he,(RelCWComplex.map n i).left_inv (by rwa [RelCWComplex.source_eq])]
    exact hz
  left_inv' := by
    intro z hz
    rw [chart_val i (ball_subset_closedBall hz)]
    exact (RelCWComplex.map n i).left_inv (by rwa [RelCWComplex.source_eq])
  right_inv' := by
    rintro x ⟨z,hz,he⟩
    rw [← he,(RelCWComplex.map n i).left_inv (by rwa [RelCWComplex.source_eq])]
    exact Subtype.ext ((chart_val i (ball_subset_closedBall hz)).trans he)

lemma internal_image (i : RelCWComplex.cell A.carrier n) :
    A.internalMap i '' ball 0 1 = A.cell i :=
  (A.internalMap i).image_source_eq_target

lemma internal_closed (i : RelCWComplex.cell A.carrier n) (x : A.carrier) :
    x ∈ A.internalMap i '' closedBall 0 1 ↔ x.val ∈ RelCWComplex.closedCell n i := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,(chart_val i hz).symm⟩
  · rintro ⟨z,hz,he⟩
    exact ⟨z,hz,Subtype.ext ((chart_val i hz).trans he)⟩

/-- Pass from a CW structure on a subset to one on the whole subtype, retaining
the exact same cell indices and the same open cells. -/
@[instance_reducible] def internal (A : Stage) : CWComplex (Set.univ : Set A.carrier) where
  cell := RelCWComplex.cell A.carrier
  map := fun _ i => A.internalMap i
  source_eq := fun _ _ => rfl
  continuousOn := by
    intro n i
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    have h := (RelCWComplex.continuousOn n i).domRestrict
    convert! h using 1
    exact funext fun y => chart_val i y.property
  continuousOn_symm := by
    intro n i
    apply (RelCWComplex.continuousOn_symm n i).comp continuous_subtype_val.continuousOn
    rintro x ⟨z,hz,he⟩
    rw [← he]
    exact (RelCWComplex.map n i).map_source (by rwa [RelCWComplex.source_eq])
  pairwiseDisjoint' := by
    intro i _ j _ hij
    change Disjoint (A.internalMap i.2 '' ball 0 1) (A.internalMap j.2 '' ball 0 1)
    rw [internal_image,internal_image]
    exact Set.disjoint_left.mpr fun x hi hj => hij (Stage.part_unique (x:=x) (j:=i) (k:=j) hi hj)
  mapsTo' := by
    intro n i
    obtain ⟨J,hJ⟩ := CWComplex.mapsTo' n i
    refine ⟨J, fun z hz => ?_⟩
    have hh := hJ hz
    obtain ⟨m,hm,j,hj,hmem⟩ := by simpa only [Set.mem_iUnion] using hh
    refine Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨hm,Set.mem_iUnion.mpr
      ⟨j,Set.mem_iUnion.mpr ⟨hj, (internal_closed j _).mpr ?_⟩⟩⟩⟩
    change (A.chart i z).val ∈ RelCWComplex.closedCell (C:=A.carrier) m j
    rw [chart_val i (sphere_subset_closedBall hz)]
    exact hmem
  closed' := by
    intro K _ hK
    have hu : IsClosed (Subtype.val '' K : Set A.ambient) := by
      apply (CWComplex.closed A.carrier _ (by rintro _ ⟨x,_,rfl⟩; exact x.property)).mpr
      intro n i
      have hh := (RelCWComplex.isClosed (C := A.carrier)).isClosedMap_subtype_val _ (hK n i)
      have he : Subtype.val '' (K ∩ A.internalMap i '' closedBall 0 1) =
          Subtype.val '' K ∩ RelCWComplex.closedCell n i := by
        ext z
        constructor
        · rintro ⟨x,⟨hx,hy⟩,rfl⟩
          exact ⟨⟨x,hx,rfl⟩,(internal_closed i _).mp hy⟩
        · rintro ⟨⟨x,hx,rfl⟩,hy⟩
          exact ⟨x,⟨hx,(internal_closed i _).mpr hy⟩,rfl⟩
      rw [← he]
      exact hh
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
      hu.preimage (continuous_subtype_val : Continuous (Subtype.val : A.carrier → A.ambient))
  union' := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨⟨n,i⟩,hi⟩ := exists_part x
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr
      ⟨i,(internal_closed i _).mpr (RelCWComplex.openCell_subset_closedCell _ _ hi)⟩⟩


@[simp] theorem internal_openCell (i : RelCWComplex.cell A.carrier n) :
    letI := A.internal
    RelCWComplex.openCell (C := (Set.univ : Set A.carrier)) n i = A.cell i :=
  internal_image i

end Stage

open OAI.EilenbergGanea.CWCover

section Sheets
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
  [CWComplex (Set.univ : Set X)] {p : E → X}

/-- A lifted open cell maps homeomorphically to its base cell. We take the domain
inside the universal subset, as required by the definition of a tower stage. -/
theorem sheet_homeo (hp : IsCoveringMap p) {n : ℕ} (c : LiftedCell (p := p) n) :
    ∃ e : {z : (Set.univ : Set E) // z.val ∈ liftedOpenCell hp c} ≃ₜ
        RelCWComplex.openCell n c.1, ∀ z, (e z).val = p z.val.val := by
  let S := {z : (Set.univ : Set E) | z.val ∈ liftedOpenCell hp c}
  let T := RelCWComplex.openCell n c.1
  let u := RelCWComplex.map n c.1
  have ht (x : T) : x.val ∈ u.target := by
    rw [← u.image_source_eq_target, RelCWComplex.source_eq]
    exact x.property
  have hu (x : T) : u.symm x.val ∈ ball 0 1 := by
    rw [← RelCWComplex.source_eq n c.1]
    exact u.map_target (ht x)
  let a : C(T,Disk n) :=
    ⟨fun x => ⟨u.symm x.val,ball_subset_closedBall (hu x)⟩,
      ((RelCWComplex.continuousOn_symm n c.1).comp_continuous continuous_subtype_val
        ht).subtype_mk _⟩
  have project (z : S) : p z.val.val ∈ T := by
    change p z.val.val ∈ RelCWComplex.openCell n c.1
    rw [← projection_liftedOpenCell hp c]
    exact ⟨_,z.property,rfl⟩
  let toBase : C(S,T) := ⟨fun z => ⟨p z.val.val,project z⟩,
    (hp.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk project⟩
  let up : C(T,S) := ⟨fun x => ⟨⟨cellLift hp c (a x),trivial⟩,a x,hu x,rfl⟩,by fun_prop⟩
  have right (x : T) : toBase (up x) = x :=
    Subtype.ext ((cellLift_project hp c (a x)).trans (u.right_inv (ht x)))
  have inj : Function.Injective toBase := by
    intro v w he
    obtain ⟨z,hz,hzv⟩ := v.property
    obtain ⟨z₂,hw,hzw⟩ := w.property
    have hh : p (cellLift hp c z) = p (cellLift hp c z₂) :=
      (congrArg p hzv).trans ((congrArg (fun x : T => x.val) he).trans (congrArg p hzw.symm))
    rw [cellLift_project hp c z, cellLift_project hp c z₂] at hh
    have heq : z = z₂ := Subtype.ext (u.injOn
      (by rw [RelCWComplex.source_eq]; exact hz)
      (by rw [RelCWComplex.source_eq]; exact hw) hh)
    subst z₂
    exact Subtype.ext (Subtype.ext (hzv.symm.trans hzw))
  exact ⟨⟨⟨toBase,up,fun z => inj (right _),right⟩,toBase.continuous,up.continuous⟩,fun _ => rfl⟩

end Sheets


section Restrict
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- Regard a continuous map as a map on the universal subtype of its domain. -/
def onUniv (p : C(E, X)) : C((Set.univ : Set E), X) :=
  ⟨fun z => p z.val,p.continuous.comp continuous_subtype_val⟩

theorem CyclicCover.on_univ {p : C(E, X)} (hp : CyclicCover p) : CyclicCover (onUniv p) := by
  obtain ⟨hc,hs,hE,D,h0,ha,hd,hu⟩ := hp
  let e := Homeomorph.Set.univ E
  let : PathConnectedSpace E := hE
  refine ⟨hc.comp_homeomorph e,hs.comp e.surjective,
    e.symm.surjective.pathConnectedSpace e.symm.continuous,
    fun k => e.trans ((D k).trans e.symm), ?_,?_,?_,?_⟩
  · intro x
    exact Subtype.ext (h0 x.val)
  · intro m n x
    exact Subtype.ext (ha m n x.val)
  · intro m x
    exact hd m x.val
  · intro x y he
    obtain ⟨k,hk,huniq⟩ := hu x.val y.val he
    exact ⟨k, Subtype.ext hk, fun n hn => huniq n (congrArg (fun z : (Set.univ : Set E) =>
      z.val) hn)⟩

theorem range_onUniv {p : C(E, X)} {x : X} {e : E} (he : p e = x) :
    (FundamentalGroup.mapOfEq (onUniv p) (x := ⟨e,trivial⟩) (y := x) he).range =
    (FundamentalGroup.mapOfEq p he).range := by
  apply le_antisymm
  · rintro _ ⟨⟨⟨γ⟩⟩,rfl⟩
    exact ⟨FundamentalGroup.fromPath (.mk (γ.map continuous_subtype_val)),rfl⟩
  · rintro _ ⟨⟨⟨γ⟩⟩,rfl⟩
    exact ⟨FundamentalGroup.fromPath (.mk (γ.map (Homeomorph.Set.univ E).symm.continuous)),rfl⟩

end Restrict

/-- Only the usual existence of a topological cyclic covering attached to a
surjective character. No cell structure at all is required on its domain. -/
def TopologicalCovers (A : Stage.{u}) : Prop :=
  ∀ (x : A.carrier) (χ : FundamentalGroup A.carrier x →* Multiplicative ℤ),
    Function.Surjective χ →
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E,A.carrier)), CyclicCover p ∧
      ∃ (e : E) (he : p e = x), χ.ker = (FundamentalGroup.mapOfEq p he).range

theorem realizesCyclicCovers_of_topological {A : Stage} (h : TopologicalCovers A) :
    RealizesCyclicCovers A := by
  intro x χ hχ
  obtain ⟨E,t,p,hp,e,he,hker⟩ := h x χ hχ
  have hc : IsCoveringMap p := hp.1
  let := A.internal
  let : T2Space E := t2Space hc
  let := cwComplex hc
  have hd : DimLETwo (Set.univ : Set E) := cwComplex_dimension_le hc 2 A.dim
  let D : Stage := { ambient := E, carrier := Set.univ, dim := hd }
  refine ⟨D,onUniv p,hp.on_univ,?_,⟨e,trivial⟩,he,hker.trans (range_onUniv he).symm⟩
  intro n c
  let i := liftedCellEquiv hc n c
  refine ⟨i.1,?_⟩
  have hcell : D.cell c = {z : (Set.univ : Set E) | z.val ∈ liftedOpenCell hc i} := by
    change {z : (Set.univ : Set E) | z.val ∈ RelCWComplex.map n c '' ball 0 1} = _
    rw [← liftedMap_cell hc c, liftedMap_image_ball]
  obtain ⟨b,hb⟩ := sheet_homeo hc i
  have hbase : RelCWComplex.openCell (C := Set.univ) n i.1 = A.cell i.1 :=
    Stage.internal_openCell _
  exact ⟨(Homeomorph.setCongr hcell).trans (b.trans (Homeomorph.setCongr hbase)),
    fun z => hb (Homeomorph.setCongr hcell z)⟩


/-- A stage is realized as an actual subcomplex of a contractible two-complex. -/
def IsSubcomplexOfContractible (B : Stage.{u}) : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E) (_ : T2Space E) (_ : CWComplex (Set.univ : Set E))
    (_ : ContractibleSpace E) (hd : DimLETwo (Set.univ : Set E))
    (S : CWComplex.Subcomplex (Set.univ : Set E)), B = subspaceStage hd S

/-- This variant of approximation allows changing the target CW structure too.
The auxiliary finite model may for example be a triangulated replacement of a
finite subcomplex of the target. Its map back need not be a tower or be cellular. -/
def FiniteModel {P : Type*} [TopologicalSpace P] (B : Stage.{u}) (f : C(P, B.carrier)) : Prop :=
  ∃ (D : Stage.{u}), IsSubcomplexOfContractible D ∧ CWComplex.Finite D.carrier ∧
    ∃ (g : C(P,D.carrier)) (r : C(D.carrier,B.carrier)), PiecewiseModel D g ∧ f.Homotopic (r.comp g)

/-- Remaining tower assumptions. In particular only the topological existence
of cyclic covers is assumed at finite connected stages. -/
structure TowerRules : Prop where
  covers : ∀ (A : Stage.{u}), CWComplex.Finite A.carrier → ConnectedSpace A.carrier →
    TopologicalCovers A
  euler : ∀ (B : Stage.{u}), IsSubcomplexOfContractible B → CWComplex.Finite B.carrier →
    ∀ (A : Stage.{u}) (q : C(A.carrier,B.carrier)), Tower A B q → CWComplex.Finite A.carrier →
    ConnectedSpace A.carrier → EulerBound A
  positive : ∀ (B : Stage.{u}), IsSubcomplexOfContractible B → CWComplex.Finite B.carrier →
    PositiveTowerCriterion B

theorem FiniteModel.null {P : Type*} [TopologicalSpace P] {B : Stage.{u}}
    {f : C(P, B.carrier)} (hf : FiniteModel B f) (hr : TowerRules.{u}) : f.Nullhomotopic := by
  obtain ⟨D,hd,hfin,g,r,hg,h⟩ := hf
  have ht : TowerInputs D := {
    covers := fun A _ _ hA hc => realizesCyclicCovers_of_topological (hr.covers A hA hc)
    euler := hr.euler D hd hfin }
  obtain ⟨x,hx⟩ := ((hg.factors ht).null (hr.positive D hd hfin)).comp_right r
  exact ⟨x,h.trans hx⟩

/-- Finite models for maps from cubical spheres and finite connected test
complexes, with the choice of model depending on the map. -/
structure Models (B : Stage.{u}) : Prop where
  spheres : ∀ (n : ℕ) (f : C(CubeSphere (Fin (n+2)),B.carrier)), FiniteModel B f
  tests : ∀ (A : Stage.{u}) (_ : CWComplex.Finite A.carrier) (_ : ConnectedSpace A.carrier)
    (a : A.carrier), ¬ MapsOntoZ (FundamentalGroup A.carrier a) →
    ∀ f : C(A.carrier,B.carrier), FiniteModel B f

theorem Models.conclusion {B : Stage.{u}} (h : Models B) (hr : TowerRules.{u})
    (hp : FiniteRealizations B) : Aspherical B.carrier ∧
    ∀ x : B.carrier, LocallyIndicable (FundamentalGroup B.carrier x) := by
  refine ⟨fun x n => homotopyGroup_subsingleton_of_null x
    (fun f => (h.spheres n f).null hr), ?_⟩
  intro x H hfg hnt
  by_contra hn
  obtain ⟨P,hf,hc,a,g,hg,hz,him⟩ := hp x H hfg hn
  have hnull := (h.tests P hf hc a hz g).null hr
  have one (v : H) : v.val = 1 := by
    have hu : v.val ∈ (FundamentalGroup.mapOfEq g hg).range := him.symm ▸ v.property
    obtain ⟨z, he⟩ := hu
    exact he.symm.trans (fundamentalGroup_mapOfEq_eq_one hnull hg z)
  obtain ⟨v, w, hvw⟩ := exists_pair_ne H
  exact hvw (Subtype.ext ((one v).trans (one w).symm))

/-- Transfer asphericity and local indicability through a contractible
covering, given finite models and tower rules for its lifted subcomplexes. -/
theorem corollary_via_models {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
    [CWComplex (Set.univ : Set X)] [T2Space X] {p : E → X} (hp : IsCoveringMap p)
    (hs : Function.Surjective p) [ContractibleSpace E] (hd : DimLETwo (Set.univ : Set X))
    (S : CWComplex.Subcomplex (Set.univ : Set X)) (hr : TowerRules.{u})
    (hm : ∀ B : Stage.{u}, IsSubcomplexOfContractible B → Models B)
    (hreal : ∀ B : Stage.{u}, IsSubcomplexOfContractible B → FiniteRealizations B) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker := by
  let : T2Space E := t2Space hp
  let := cwComplex hp
  have he : DimLETwo (Set.univ : Set E) := cwComplex_dimension_le hp 2 hd
  let T := liftedSubcomplex hp S
  let B := subspaceStage he T
  have hB : IsSubcomplexOfContractible B :=
    ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,he,T,rfl⟩
  obtain ⟨ha,hi⟩ := (hm B hB).conclusion hr (hreal B hB)
  exact transfer hp hs S ha hi

end CyclicTowers.Topology
