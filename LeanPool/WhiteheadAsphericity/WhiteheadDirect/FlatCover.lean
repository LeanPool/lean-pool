/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TopologyImports

/-!
## Trivializing a locally constant cocycle

A local chart records a point of the base and a group element in one chosen
coordinate system. Give the total space the topology induced by its sheets.
On a simply connected base the identity lifts, producing compatible local
coordinates. On a connected chart the coordinate is constant.
-/

@[expose] public section

open Set Topology
noncomputable section
namespace WhiteheadDirect

variable {X J G : Type*} [TopologicalSpace X] [Group G]

private structure FlatPoint (X G : Type*) where
  base : X
  num : G

private abbrev flatTopology (U : J → Set X) (op : ∀ i, IsOpen (U i))
    (s : J → G → X → FlatPoint X G) : TopologicalSpace (FlatPoint X G) where
  IsOpen T := ∀ i a, IsOpen {x | x ∈ U i ∧ s i a x ∈ T}
  isOpen_univ := by
    intro i a
    simpa using op i
  isOpen_inter := by
    intro S T hS hT i a
    convert (hS i a).inter (hT i a) using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
    tauto
  isOpen_sUnion := by
    intro S hS i a
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx, hx'⟩
    obtain ⟨T, ht, h⟩ := Set.mem_sUnion.mp hx'
    exact Filter.mem_of_superset ((hS T ht i a).mem_nhds (show x ∈ _ from ⟨hx,h⟩))
      fun _ hy => ⟨hy.1, Set.mem_sUnion.mpr ⟨T,ht,hy.2⟩⟩

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- A constant transition cocycle on an open cover admits locally constant potentials. -/
theorem flatLocal (U : J → Set X) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (g : J → J → G)
    (law : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g j k * g i j = g i k) :
    ∃ p : J → X → G,
      (∀ i x, x ∈ U i → ∃ D : Set X, IsOpen D ∧ x ∈ D ∧ ∀ y ∈ D, p i y = p i x) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → p j x = g i j * p i x := by
  choose c hc using cov
  let s (i : J) (a : G) (x : X) : FlatPoint X G := ⟨x, (g (c x) i)⁻¹ * a⟩
  let coord (i : J) (z : FlatPoint X G) := g (c z.base) i * z.num
  let proj : FlatPoint X G → X := FlatPoint.base
  let sheet (i : J) (a : G) := {z | proj z ∈ U i ∧ coord i z = a}
  have section_coord (i : J) (a : G) (x : X) : coord i (s i a x) = a :=
    mul_inv_cancel_left _ _
  have trans (z : FlatPoint X G) (i j : J) (hi : proj z ∈ U i) (hj : proj z ∈ U j) :
      coord j z = g i j * coord i z := by
    dsimp only [coord]
    rw [← mul_assoc, law _ _ _ z.base (hc _) hi hj]
  let : TopologicalSpace (FlatPoint X G) := flatTopology U op s
  have sheet_open (i : J) (a : G) : IsOpen (sheet i a) := by
    intro j b
    change IsOpen {x | x ∈ U j ∧ x ∈ U i ∧ coord i (s j b x) = a}
    by_cases h : g j i * b = a
    · convert (op j).inter (op i) using 1
      ext x
      exact ⟨fun hx => ⟨hx.1,hx.2.1⟩, fun hx =>
        ⟨hx.1,hx.2, by rw [trans _ j i hx.1 hx.2, section_coord, h]⟩⟩
    · convert (isOpen_empty : IsOpen (∅ : Set X)) using 1
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hj,hi,e⟩
      rw [trans _ j i hj hi, section_coord] at e
      exact h e
  have cover : IsCoveringMap proj := by
    intro x
    let i := c x
    have sur (a : G) : SurjOn proj (sheet i a) (U i) :=
      fun y hy => ⟨s i a y, ⟨hy, section_coord i a y⟩, rfl⟩
    have inj (a : G) : InjOn proj (sheet i a) := by
      rintro ⟨y,b⟩ ⟨_,hb⟩ ⟨z,d⟩ ⟨_,hd⟩ he
      change y = z at he
      subst z
      exact congrArg (FlatPoint.mk y) (mul_left_cancel (a := g (c y) i) (hb.trans hd.symm))
    have disj : Pairwise (Function.onFun Disjoint (sheet i)) := by
      intro a b hab
      exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.2.symm.trans hb.2)
    have all : proj ⁻¹' U i ⊆ ⋃ a, sheet i a :=
      fun z hz => mem_iUnion.mpr ⟨coord i z,hz,rfl⟩
    have opened (a : G) {D : Set X} (hd : D ⊆ U i) :
        IsOpen D ↔ IsOpen (proj ⁻¹' D ∩ sheet i a) := by
      constructor
      · intro h
        have hp : IsOpen (proj ⁻¹' D) := fun j _ => (op j).inter h
        exact hp.inter (sheet_open i a)
      · intro h
        convert h i a using 1
        ext y
        exact ⟨fun hy => ⟨hd hy,hy,hd hy,section_coord i a y⟩, fun hy => hy.2.1⟩
    let : Nonempty (X → FlatPoint X G) := ⟨fun y => ⟨y,1⟩⟩
    let : TopologicalSpace G := ⊥
    let : DiscreteTopology G := ⟨rfl⟩
    refine (IsEvenlyCovered.of_trivialization (t :=
      IsOpen.trivializationDiscrete (sheet i) (U i) (op i) opened inj sur disj all)
      ?_).to_isEvenlyCovered_preimage
    rw [IsOpen.trivializationDiscrete_baseSet]
    exact hc x
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨L, ⟨_, hL⟩, _⟩ := cover.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x₀ ⟨x₀,1⟩ rfl
  have base (x : X) : proj (L x) = x := congrFun hL x
  refine ⟨fun i x => coord i (L x), ?_, ?_⟩
  · intro i x hx
    refine ⟨L ⁻¹' sheet i (coord i (L x)), (sheet_open i _).preimage L.continuous,
      ⟨(base x).symm ▸ hx,rfl⟩,fun _ hy => hy.2⟩
  · intro i j x hi hj
    exact trans _ i j ((base x).symm ▸ hi) ((base x).symm ▸ hj)

/-- On connected charts the same potentials are constants, one for each chart. -/
theorem flatGlobal (U : J → Set X) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (g : J → J → G)
    (law : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g j k * g i j = g i k)
    (conn : ∀ i, IsConnected (U i)) :
    ∃ q : J → G, ∀ i j x, x ∈ U i → x ∈ U j → q j = g i j * q i := by
  obtain ⟨p,hp,ht⟩ := flatLocal U op cov g law
  choose a ha using fun i => (conn i).nonempty
  have chartValue (i : J) (x : X) (hx : x ∈ U i) : p i (a i) = p i x := by
    let : ConnectedSpace (U i) := isConnected_iff_connectedSpace.mp (conn i)
    have h : IsLocallyConstant (fun y : U i => p i y.val) := by
      apply (IsLocallyConstant.iff_exists_open _).mpr
      intro y
      obtain ⟨D,hd,hy,h⟩ := hp i y y.property
      exact ⟨Subtype.val ⁻¹' D,hd.preimage continuous_subtype_val,hy,fun z hz => h z hz⟩
    exact h.apply_eq_of_preconnectedSpace ⟨a i, ha i⟩ ⟨x,hx⟩
  refine ⟨fun i => p i (a i), ?_⟩
  intro i j x hi hj
  dsimp only
  rw [chartValue i x hi, chartValue j x hj, ht i j x hi hj]

end WhiteheadDirect
