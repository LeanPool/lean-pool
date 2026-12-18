/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin, Kim Morrison
-/
-- Modified by Lean Pool for this import.
/-
The local sheet proof in CharacterCover.covering adapts a construction by Kim Morrison.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0, see LICENSE.
Source: TauCetiProject/TauCeti, commit 22551463964c5558f34eb05c0bf847b3daa36760,
TauCeti/AlgebraicTopology/UniversalCover/Covering.lean.
Changes: direct integer fibers and a different topology from path weights.
-/
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Realization

/-!
# Cyclic covers from integer characters

Direct construction of the cover of an epimorphism, using integer weights on paths.
For the local sheet argument compare Kim Morrison's universal cover construction
in mathlib4#38292 and TauCeti/AlgebraicTopology/UniversalCover/Covering.lean.
Here the topology is defined directly on pairs consisting of a point and an integer,
so we do not need a prior universal cover, an orbit space or a deck group computation.
-/
@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace CyclicTowers.Topology
universe u

/-- A basis condition satisfied on locally path connected, semilocally simply
connected spaces. Paths in the chosen open neighbourhood are compared in X. -/
def GoodNeighborhoods (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧
    ∀ {y : X} (a b : Path x y), Set.range a ⊆ U → Set.range b ⊆ U → a.Homotopic b

namespace CharacterCover

/-- An integer-valued path cocycle used to construct a cyclic covering space. -/
structure Weight (X : Type*) [TopologicalSpace X] where
  /-- Assign an integer to each path, including paths between distinct endpoints. -/
  val : ∀ {a b : X}, Path a b → ℤ
  zero : ∀ a, val (Path.refl a) = 0
  add : ∀ {a b c} (p : Path a b) (q : Path b c), val (p.trans q) = val p + val q
  hom : ∀ {a b} {p q : Path a b}, p.Homotopic q → val p = val q

variable {X : Type u} [TopologicalSpace X] {x : X}

section Anchors
open Path.Homotopic.Quotient
variable [PathConnectedSpace X] (χ : FundamentalGroup X x →* Multiplicative ℤ)

/-- Choose a homotopy class of paths joining two points of the path-connected base. -/
def anchor (x y : X) : Path.Homotopic.Quotient x y := by
  classical
  exact if h : x = y then h ▸ Path.Homotopic.Quotient.refl x
    else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)

private lemma anchor_self (x : X) : anchor x x = Path.Homotopic.Quotient.refl x := by
  simp [anchor]

/-- Turn a path into a based loop by adjoining the chosen anchors at its two ends. -/
def loop {a b : X} (x : X) (p : Path a b) : Path.Homotopic.Quotient x x :=
  ((anchor x a).trans (.mk p)).trans (anchor x b).symm

lemma loop_add {a b c : X} (x : X) (p : Path a b) (q : Path b c) :
    loop x (p.trans q) = (loop x p).trans (loop x q) := by
  simp only [loop,mk_trans,trans_assoc]
  rw [← trans_assoc (anchor x b).symm, symm_trans, refl_trans]

/-- The integer path cocycle induced by the given fundamental-group character. -/
def weight : Weight X where
  val p := (χ (FundamentalGroup.fromPath (loop x p))).toAdd
  zero a := by
    simp only [loop,mk_refl,trans_refl,trans_symm]
    change (χ 1).toAdd = 0
    rw [map_one]
    rfl
  add p q := by
    rw [loop_add]
    change (χ (FundamentalGroup.fromPath (loop x q) *
      FundamentalGroup.fromPath (loop x p))).toAdd = _
    rw [map_mul, mul_comm]
    rfl
  hom := by
    intro a b p q h
    simp only [loop,Path.Homotopic.Quotient.eq.mpr h]

theorem weight_loop (p : Path x x) :
    (weight χ).val p = (χ (FundamentalGroup.fromPath (.mk p))).toAdd := by
  have h := trans_symm (Path.Homotopic.Quotient.refl x)
  rw [refl_trans] at h
  simp only [weight,loop,anchor_self,refl_trans,h,trans_refl]

end Anchors

/-- A sheet is specified by the endpoint and the integer transport coordinate. -/
@[ext] structure Point (w : Weight X) where
  /-- The point of the base space under the lift. -/
  base : X
  /-- The integer sheet coordinate of a point in the cover. -/
  num : ℤ

variable {w : Weight X}

/-- Transport a point of the cover along a path by adding the path's weight. -/
def step (z : Point w) {y : X} (p : Path z.base y) : Point w := ⟨y,z.num + w.val p⟩

instance (w : Weight X) : TopologicalSpace (Point w) where
  IsOpen S := ∀ z ∈ S, ∃ U : Set X, IsOpen U ∧ z.base ∈ U ∧
    ∀ {y : X} (p : Path z.base y), Set.range p ⊆ U → step z p ∈ S
  isOpen_univ := fun _ _ => ⟨univ,isOpen_univ,trivial,fun _ _ => trivial⟩
  isOpen_inter := by
    intro S T hs ht z hz
    obtain ⟨U,hu,hzu,ha⟩ := hs z hz.1
    obtain ⟨V,hv,hzv,hb⟩ := ht z hz.2
    exact ⟨U ∩ V,hu.inter hv,⟨hzu,hzv⟩,fun p h =>
      ⟨ha p (h.trans inter_subset_left),hb p (h.trans inter_subset_right)⟩⟩
  isOpen_sUnion := by
    intro S hs z hz
    obtain ⟨U,hu,hz⟩ := Set.mem_sUnion.mp hz
    obtain ⟨V,hv,hzv,h⟩ := hs U hu z hz
    exact ⟨V,hv,hzv,fun p hp => Set.mem_sUnion.mpr ⟨U,hu,h p hp⟩⟩

theorem open_criterion {S : Set (Point w)} : IsOpen S ↔
    ∀ z ∈ S, ∃ U : Set X, IsOpen U ∧ z.base ∈ U ∧
      ∀ {y : X} (p : Path z.base y), Set.range p ⊆ U → step z p ∈ S := Iff.rfl

/-- The continuous projection from the cyclic cover to the base. -/
def proj (w : Weight X) : C(Point w,X) :=
  ⟨Point.base,continuous_def.mpr fun U hU => open_criterion.mpr fun _ hz =>
    ⟨U,hU,hz,fun p h => h p.target_mem_range⟩⟩

theorem proj_open [LocallyPathConnectedSpace X] (w : Weight X) : IsOpenMap (proj w) := by
  intro S hs
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨U,hu,hzu,h⟩ := open_criterion.mp hs z hz
  obtain ⟨V,⟨hv,hzv,hpc⟩,hvu⟩ := (isOpen_isPathConnected_basis z.base).mem_iff.mp
    (hu.mem_nhds hzu)
  refine Filter.mem_of_superset (hv.mem_nhds hzv) ?_
  intro y hy
  let j := hpc.joinedIn z.base hzv y hy
  exact ⟨_,h j.somePath (by rintro _ ⟨t,rfl⟩; exact hvu (j.somePath_mem t)),rfl⟩

/-- The neighborhood obtained by transporting a fixed lift along paths in the base neighborhood. -/
def sheet (w : Weight X) (x : X) (U : Set X) (n : ℤ) : Set (Point w) :=
  {z | ∃ p : Path x z.base, Set.range p ⊆ U ∧ z.num = n + w.val p}

theorem sheet_open {U : Set X} (hU : IsOpen U) (x : X) (n : ℤ) : IsOpen (sheet w x U n) := by
  apply open_criterion.mpr
  rintro z ⟨p,hp,hn⟩
  refine ⟨U,hU,hp p.target_mem_range,?_⟩
  intro y q hq
  have h : Set.range (p.trans q) ⊆ U := by
    rw [Path.trans_range]
    exact Set.union_subset hp hq
  refine ⟨p.trans q,h,?_⟩
  change z.num + w.val q = n + w.val (p.trans q)
  rw [hn,w.add,add_assoc]

theorem covering [LocallyPathConnectedSpace X] (good : GoodNeighborhoods X) (w : Weight X) :
    IsCoveringMap (proj w) := by
  intro x
  obtain ⟨U,hu,hx,hpc,hthin⟩ := good x
  let S := sheet w x U
  have sur (i : ℤ) : (S i).SurjOn (proj w) U := by
    intro y hy
    let j := hpc.joinedIn x hx y hy
    exact ⟨⟨y,i+w.val j.somePath⟩,
      ⟨j.somePath,by rintro _ ⟨t,rfl⟩; exact j.somePath_mem t,rfl⟩,rfl⟩
  have inj (i : ℤ) : (S i).InjOn (proj w) := by
    rintro ⟨a,m⟩ ⟨p,hp,hm⟩ ⟨b,n⟩ ⟨q,hq,hn⟩ hab
    change a = b at hab
    subst b
    exact Point.ext rfl (hm.trans ((congrArg (i + ·) (w.hom (hthin p q hp hq))).trans hn.symm))
  have disj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨p,hp,hi⟩ ⟨q,hq,hj⟩
    rw [w.hom (hthin p q hp hq)] at hi
    exact hij (add_right_cancel (hi.symm.trans hj))
  have allS : proj w ⁻¹' U ⊆ ⋃ i, S i := by
    intro z hz
    let j := hpc.joinedIn x hx z.base hz
    exact Set.mem_iUnion.mpr ⟨z.num - w.val j.somePath,j.somePath,
      by rintro _ ⟨t,rfl⟩; exact j.somePath_mem t, (sub_add_cancel _ _).symm⟩
  have op (i : ℤ) {V : Set X} (hv : V ⊆ U) : IsOpen V ↔ IsOpen (proj w ⁻¹' V ∩ S i) := by
    refine ⟨fun h => (h.preimage (proj w).continuous).inter (sheet_open hu x i),fun h => ?_⟩
    have hh := proj_open w _ h
    rwa [Set.image_preimage_inter,Set.inter_eq_left.mpr (hv.trans (sur i))] at hh
  let : Nonempty (X → Point w) := ⟨fun y => ⟨y,0⟩⟩
  refine (IsEvenlyCovered.of_trivialization (t :=
    IsOpen.trivializationDiscrete S U hu op inj sur disj allS) ?_).to_isEvenlyCovered_preimage
  rw [IsOpen.trivializationDiscrete_baseSet]
  exact hx



private theorem val_cast {a b a' b' : X} (γ : Path a b) (ha : a' = a) (hb : b' = b) :
    w.val (γ.cast ha hb) = w.val γ := by subst a' b'; rfl

section Lift

local instance iContractible : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩

local instance iLocal : LocallyPathConnectedSpace I :=
  Convex.locallyPathConnectedSpace ℝ (convex_Icc (0 : ℝ) 1)

/-- The path along the initial segment of a curve up to the indicated time. -/
def init (γ : C(I, X)) (t : I) : Path (γ 0) (γ t) :=
  (PathConnectedSpace.somePath 0 t).map γ.continuous

/-- The lifted curve starting at the prescribed integer coordinate. -/
def along (w : Weight X) (γ : C(I, X)) (m : ℤ) (t : I) : Point w :=
  ⟨γ t,m + w.val (init γ t)⟩

theorem along_continuous (w : Weight X) (γ : C(I, X)) (m : ℤ) :
    Continuous (along w γ m) := by
  apply continuous_def.mpr
  intro S hs
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨U,hu,hzu,h⟩ := open_criterion.mp hs (along w γ m t) ht
  obtain ⟨V,⟨hv,htv,hpc⟩,hvu⟩ := (isOpen_isPathConnected_basis t).mem_iff.mp
    ((hu.preimage γ.continuous).mem_nhds (show t ∈ γ ⁻¹' U from hzu))
  refine Filter.mem_of_superset (hv.mem_nhds htv) ?_
  intro r hr
  let j := hpc.joinedIn t htv r hr
  let q := j.somePath.map γ.continuous
  have hq : Set.range q ⊆ U := by
    rintro _ ⟨s,rfl⟩
    exact hvu (j.somePath_mem s)
  have he : w.val (init γ r) = w.val (init γ t) + w.val q := by
    have hh := w.hom ((SimplyConnectedSpace.paths_homotopic
      (PathConnectedSpace.somePath 0 r) ((PathConnectedSpace.somePath 0 t).trans j.somePath)).map γ)
    rw [Path.map_trans,w.add] at hh
    exact hh
  have hz : along w γ m r = step (along w γ m t) q := by
    refine Point.ext rfl ?_
    change m + w.val (init γ r) = m + w.val (init γ t) + w.val q
    rw [he,add_assoc]
  exact (show along w γ m r ∈ S from hz.symm ▸ h q hq)

theorem along_start {a b : X} (w : Weight X) (γ : Path a b) (m : ℤ) :
    along w γ.toContinuousMap m 0 = ⟨a,m⟩ := by
  have hh := w.hom ((SimplyConnectedSpace.paths_homotopic
    (PathConnectedSpace.somePath (0 : I) 0) (Path.refl 0)).map γ.toContinuousMap)
  have he : w.val (init γ.toContinuousMap 0) = 0 := hh.trans (w.zero (γ 0))
  exact Point.ext γ.source ((congrArg (m + ·) he).trans (add_zero _))

theorem along_end {a b : X} (w : Weight X) (γ : Path a b) (m : ℤ) :
    along w γ.toContinuousMap m 1 = ⟨b,m + w.val γ⟩ := by
  let idPath : Path (0 : I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩
  have hh := w.hom ((SimplyConnectedSpace.paths_homotopic
    (PathConnectedSpace.somePath (0 : I) 1) idPath).map γ.toContinuousMap)
  have he : w.val (init γ.toContinuousMap 1) = w.val γ :=
    hh.trans (val_cast γ γ.source γ.target)
  exact Point.ext γ.target (congrArg (m + ·) he)

/-- Lift a path from a prescribed point above its initial endpoint. -/
def lift (w : Weight X) {a b : X} (γ : Path a b) (m : ℤ) :
    Path (⟨a,m⟩ : Point w) ⟨b,m + w.val γ⟩ :=
  ⟨⟨along w γ.toContinuousMap m,along_continuous ..⟩,along_start ..,along_end ..⟩

end Lift




/-- Add an integer to the sheet coordinate, fixing the projection. -/
def translate (w : Weight X) (k : ℤ) (z : Point w) : Point w := ⟨z.base,k + z.num⟩

theorem translate_continuous (w : Weight X) (k : ℤ) : Continuous (translate w k) := by
  apply continuous_def.mpr
  intro S hs
  apply open_criterion.mpr
  intro z hz
  obtain ⟨U,hu,hzu,h⟩ := open_criterion.mp hs (translate w k z) hz
  refine ⟨U,hu,hzu,?_⟩
  intro y p hp
  change translate w k (step z p) ∈ S
  have he : translate w k (step z p) = step (translate w k z) p :=
    Point.ext rfl (add_assoc _ _ _).symm
  rw [he]
  exact h p hp

/-- Integer translation as a deck homeomorphism of the cyclic cover. -/
def deck (w : Weight X) (k : ℤ) : Point w ≃ₜ Point w where
  toFun := translate w k
  invFun := translate w (-k)
  left_inv z := Point.ext rfl (neg_add_cancel_left k z.num)
  right_inv z := Point.ext rfl (add_neg_cancel_left k z.num)
  continuous_toFun := translate_continuous w k
  continuous_invFun := translate_continuous w (-k)

theorem deck_unique {z z' : Point w} (h : z.base = z'.base) : ∃! k : ℤ, deck w k z = z' := by
  refine ⟨z'.num - z.num, Point.ext h (sub_add_cancel _ _),?_⟩
  intro k hk
  exact eq_sub_iff_add_eq.mpr (congrArg Point.num hk)

section Character
variable [PathConnectedSpace X] (χ : FundamentalGroup X x →* Multiplicative ℤ)

theorem point_pathConnected (hχ : Function.Surjective χ) : PathConnectedSpace (Point (weight χ))
  := by
  let w := weight χ
  let z₀ : Point w := ⟨x,0⟩
  have conn (z : Point w) : Joined z₀ z := by
    let p : Path x z.base := PathConnectedSpace.somePath _ _
    obtain ⟨⟨⟨γ⟩⟩,hγ⟩ := hχ (Multiplicative.ofAdd (z.num - w.val p))
    have hg : w.val γ = z.num - w.val p := (weight_loop χ γ).trans
      (congrArg Multiplicative.toAdd hγ)
    have he : (⟨z.base,0 + w.val (γ.trans p)⟩ : Point w) = z := by
      refine Point.ext rfl ?_
      rw [w.add,hg,zero_add,sub_add_cancel]
    exact ⟨(lift w (γ.trans p) 0).cast rfl he.symm⟩
  exact ⟨⟨z₀⟩,fun a b => (conn a).symm.trans (conn b)⟩

theorem cyclic [LocallyPathConnectedSpace X] (good : GoodNeighborhoods X) (hχ :
  Function.Surjective χ) :
    CyclicCover (proj (weight χ)) :=
  ⟨covering good _, fun y => ⟨⟨y,0⟩,rfl⟩,point_pathConnected χ hχ, deck _,
    fun z => Point.ext rfl (zero_add z.num),
    fun m n z => Point.ext rfl (add_assoc m n z.num),
    fun _ _ => rfl, fun _ _ => deck_unique⟩

/-- The kernel consists exactly of the classes whose lifts return to the original sheet. -/
theorem range_eq [LocallyPathConnectedSpace X] (good : GoodNeighborhoods X) :
    χ.ker = (FundamentalGroup.map (proj (weight χ)) ⟨x,0⟩).range := by
  let w := weight χ
  let o : Point w := ⟨x,0⟩
  have hc := covering good w
  apply le_antisymm
  · rintro ⟨⟨γ⟩⟩ hγ
    have hg : w.val γ = 0 := (weight_loop χ γ).trans
      (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hγ))
    have he : o = ⟨x,0 + w.val γ⟩ := Point.ext rfl (by rw [hg,add_zero])
    exact ⟨FundamentalGroup.fromPath (.mk ((lift w γ 0).cast rfl he)), rfl⟩
  · rintro _ ⟨⟨⟨δ⟩⟩,rfl⟩
    let γ : Path x x := δ.map (proj w).continuous
    let L := lift w γ 0
    have he : (L : I → Point w) = δ :=
      hc.eq_of_comp_eq L.continuous δ.continuous rfl 0 (L.source.trans δ.source.symm)
    have ht : (⟨x, 0 + w.val γ⟩ : Point w) = o :=
      L.target.symm.trans ((congr_fun he 1).trans δ.target)
    have hz : w.val γ = 0 := (zero_add _).symm.trans (congrArg Point.num ht)
    apply MonoidHom.mem_ker.mpr
    exact congrArg Multiplicative.ofAdd ((weight_loop χ γ).symm.trans hz)

theorem range_eq' [LocallyPathConnectedSpace X] (good : GoodNeighborhoods X) :
    χ.ker = (FundamentalGroup.mapOfEq (proj (weight χ)) (x := ⟨x,0⟩) (y := x) rfl).range := by
  have he : FundamentalGroup.mapOfEq (proj (weight χ)) (x := ⟨x,0⟩) (y := x) rfl =
      FundamentalGroup.map (proj (weight χ)) ⟨x,0⟩ := by
    apply MonoidHom.ext
    rintro ⟨⟨γ⟩⟩
    exact FundamentalGroup.mapOfEq_apply (proj (weight χ)) (x := ⟨x,0⟩) rfl
      (FundamentalGroup.fromPath (.mk γ))
  rw [he]
  exact range_eq χ good

end Character
end CharacterCover

/-- The topological classification step, proved for every locally path connected
base having good neighborhoods. No CW structure on the cover is assumed. -/
theorem topologicalCovers_of_good (A : Stage) [ConnectedSpace A.carrier]
    [LocallyPathConnectedSpace A.carrier] (good : GoodNeighborhoods A.carrier) :
    TopologicalCovers A := by
  let : PathConnectedSpace A.carrier := .of_locallyPathConnectedSpace
  intro x χ hχ
  exact ⟨CharacterCover.Point (CharacterCover.weight χ),inferInstance,
    CharacterCover.proj _,CharacterCover.cyclic χ good hχ,⟨x,0⟩,rfl,
    CharacterCover.range_eq' χ good⟩

theorem realizesCyclicCovers_of_good (A : Stage) [ConnectedSpace A.carrier]
    [LocallyPathConnectedSpace A.carrier] (good : GoodNeighborhoods A.carrier) :
    RealizesCyclicCovers A :=
  realizesCyclicCovers_of_topological (topologicalCovers_of_good A good)


/-- A sufficient local condition, expressed without any reference to covers or lifts. -/
def SimplyConnectedBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ SimplyConnectedSpace V

theorem SimplyConnectedBasis.local {X : Type*} [TopologicalSpace X]
    (h : SimplyConnectedBasis X) : LocallyPathConnectedSpace X where
  path_connected_basis x := by
    rw [Filter.hasBasis_self]
    intro T ht
    obtain ⟨U,hut,hu,hx⟩ := mem_nhds_iff.mp ht
    obtain ⟨V,hv,hxv,hvu,hsc⟩ := h x U hu hx
    exact ⟨V,hv.mem_nhds hxv,
      isPathConnected_iff_pathConnectedSpace.mpr (by infer_instance),hvu.trans hut⟩

theorem SimplyConnectedBasis.good {X : Type*} [TopologicalSpace X]
    (h : SimplyConnectedBasis X) : GoodNeighborhoods X := by
  intro x
  obtain ⟨U,hu,hx,_,hsc⟩ := h x univ isOpen_univ trivial
  refine ⟨U,hu,hx,isPathConnected_iff_pathConnectedSpace.mpr (by infer_instance),?_⟩
  intro y p q hp hq
  have hy : y ∈ U := hp p.target_mem_range
  let aux (r : Path x y) (hr : range r ⊆ U) : Path (⟨x,hx⟩ : U) ⟨y,hy⟩ :=
    ⟨⟨fun t => ⟨r t, hr (Set.mem_range_self t)⟩, r.continuous.subtype_mk _⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩
  exact (SimplyConnectedSpace.paths_homotopic (aux p hp) (aux q hq)).map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X))

theorem topologicalCovers_of_basis (A : Stage) [ConnectedSpace A.carrier]
    (h : SimplyConnectedBasis A.carrier) : TopologicalCovers A := by
  let := h.local
  exact topologicalCovers_of_good A h.good

theorem realizesCyclicCovers_of_basis (A : Stage) [ConnectedSpace A.carrier]
    (h : SimplyConnectedBasis A.carrier) : RealizesCyclicCovers A :=
  realizesCyclicCovers_of_topological (topologicalCovers_of_basis A h)

end CyclicTowers.Topology
