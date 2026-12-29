/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.TopologyImports

/-!
# Cubical homotopy groups and covering spaces

These lemmas use Mathlib homotopy groups and covering maps. A collar
converts free nullhomotopies to homotopies relative to the boundary. The
covering transfer applies the argument in the proof of Corollary C to arbitrary subspaces.
-/

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy
open Topology
noncomputable section
namespace CyclicTowers.Topology

variable {N X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

/-- The quotient of the cube with its whole boundary collapsed to a single point. -/
abbrev CubeSphere (N : Type*) :=
  Quot (fun u v : I^N => u ∈ Cube.boundary N ∧ v ∈ Cube.boundary N)

/-- Projection onto the cubical model of a sphere. -/
def quotientPoint (u : I^N) : CubeSphere N := Quot.mk _ u

theorem continuous_quotientPoint : Continuous (@quotientPoint N) := continuous_quot_mk

theorem boundary_eq {u v : I^N} (hu : u ∈ Cube.boundary N) (hv : v ∈ Cube.boundary N) :
    quotientPoint u = quotientPoint v := Quot.sound ⟨hu, hv⟩

/-- Descend a generalized loop through the boundary quotient. -/
def descend {x : X} (f : Ω^ N X x) : C(CubeSphere N, X) :=
  ⟨Quot.lift f (fun u v h => (GenLoop.boundary f u h.1).trans (GenLoop.boundary f v h.2).symm),
    continuous_quot_lift _ (map_continuous f)⟩

private def stretch (t y : I) : I :=
  Set.projIcc 0 1 zero_le_one ((1 + (t : ℝ)) * (y : ℝ) - (t : ℝ) / 2)

private lemma stretch_start (y : I) : stretch 0 y = y := by
  simp [stretch]

private lemma stretch_zero (t : I) : stretch t 0 = 0 := by
  apply projIcc_eq_zero.mpr
  simp only [Set.Icc.coe_zero, mul_zero]
  linarith [t.property.1]

private lemma stretch_one (t : I) : stretch t 1 = 1 := by
  apply projIcc_eq_one.mpr
  simp only [Set.Icc.coe_one, mul_one]
  linarith [t.property.1]

private def resize (t : I) (y : I^N) : I^N := fun i => stretch t (y i)

private lemma resize_continuous : Continuous (fun p : I × I^N => resize p.1 p.2) :=
  continuous_pi fun _ => continuous_projIcc.comp (by fun_prop)

private lemma resize_boundary (t : I) {y : I^N} (hy : y ∈ Cube.boundary N) :
    resize t y ∈ Cube.boundary N := by
  obtain ⟨i, hi | hi⟩ := hy
  · exact ⟨i, Or.inl (by rw [resize, hi, stretch_zero])⟩
  · exact ⟨i, Or.inr (by rw [resize, hi, stretch_one])⟩

/-- Move a loop away from the boundary without moving the basepoint. -/
private def resized {x : X} (f : Ω^ N X x) : Ω^ N X x :=
  ⟨⟨fun y => f (resize 1 y), (map_continuous f).comp
      (resize_continuous.comp (continuous_const.prodMk continuous_id))⟩,
    fun _ hy => GenLoop.boundary f _ (resize_boundary _ hy)⟩

private lemma homotopic_resize {x : X} (f : Ω^ N X x) : GenLoop.Homotopic f (resized f) := by
  refine ⟨{ toFun := fun p => f (resize p.1 p.2)
            continuous_toFun := (map_continuous f).comp resize_continuous
            map_zero_left := ?_
            map_one_left := fun _ => rfl
            prop' := ?_ }⟩
  · intro y
    exact congrArg f (funext fun i => stretch_start (y i))
  · intro t y hy
    exact (GenLoop.boundary f _ (resize_boundary _ hy)).trans (GenLoop.boundary f y hy).symm

private def ramp (y : I) : I :=
  Set.projIcc 0 1 zero_le_one (min (4 * (y : ℝ)) (4 * (1 - (y : ℝ))))

private lemma ramp_zero : ramp 0 = 0 := by
  apply projIcc_eq_zero.mpr
  norm_num

private lemma ramp_one : ramp 1 = 0 := by
  apply projIcc_eq_zero.mpr
  norm_num

private lemma ramp_inner {y : I} (h : ¬ (stretch 1 y = 0 ∨ stretch 1 y = 1)) :
    ramp y = 1 := by
  simp only [stretch, projIcc_eq_zero, projIcc_eq_one, Set.Icc.coe_one, not_or] at h
  apply projIcc_eq_one.mpr
  exact le_min (by linarith [h.1]) (by linarith [h.2])

section Finite

variable [Fintype N]

/-- A time cutoff on the cube, zero on its boundary and one on the inner half cube. -/
private def cutoff (y : I^N) : ℝ := ∏ i, (ramp (y i) : ℝ)

private lemma cutoff_continuous : Continuous (@cutoff N _) := by
  apply continuous_finsetProd
  intro i _
  exact continuous_subtypeVal.comp (continuous_projIcc.comp (by fun_prop))

private lemma cutoff_boundary {y : I^N} (hy : y ∈ Cube.boundary N) : cutoff y = 0 := by
  classical
  obtain ⟨i, hi⟩ := hy
  unfold cutoff
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with h | h <;> simp [h, ramp_zero, ramp_one]

private lemma cutoff_inner {y : I^N} (hy : resize 1 y ∉ Cube.boundary N) : cutoff y = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have hi : ¬ (stretch 1 (y i) = 0 ∨ stretch 1 (y i) = 1) := fun h => hy ⟨i, h⟩
  rw [ramp_inner hi, Set.Icc.coe_one]

private def clock (t : I) (y : I^N) : I :=
  Set.projIcc 0 1 zero_le_one ((t : ℝ) * cutoff y)

private lemma clock_zero (y : I^N) : clock 0 y = 0 := by simp [clock]

private lemma clock_inner {y : I^N} (hy : resize 1 y ∉ Cube.boundary N) : clock 1 y = 1 := by
  simp [clock, cutoff_inner hy]

private lemma clock_boundary (t : I) {y : I^N} (hy : y ∈ Cube.boundary N) :
    clock t y = 0 := by simp [clock, cutoff_boundary hy]

private lemma clock_continuous : Continuous (fun p : I × I^N => clock p.1 p.2) :=
  continuous_projIcc.comp ((continuous_subtypeVal.comp continuous_fst).mul
    (cutoff_continuous.comp continuous_snd))


omit [Fintype N] in
/-- If two loops in a space are followed by a freely nullhomotopic map, their images
are homotopic relative to the boundary. All changes of basepoint are absorbed by the collar. -/
theorem post_nullhomotopic [Finite N] {y : Y} (u v : Ω^ N Y y) {F : C(Y, X)} (hF :
  F.Nullhomotopic) :
    (F.comp u.val).HomotopicRel (F.comp v.val) (Cube.boundary N) := by
  let := Fintype.ofFinite N
  obtain ⟨x, ⟨H⟩⟩ := hF
  let endpoint : C(I^N, X) :=
    ⟨fun z => H (clock 1 z, y), H.continuous.comp
      ((clock_continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)⟩
  have move (w : Ω^ N Y y) : (F.comp w.val).HomotopicRel endpoint (Cube.boundary N) := by
    refine ((show w.val.HomotopicRel (resized w).val _ from homotopic_resize
      w).comp_continuousMap F).trans ?_
    refine ⟨{ toFun := fun p => H (clock p.1 p.2, resized w p.2)
              continuous_toFun := H.continuous.comp
                (clock_continuous.prodMk ((map_continuous (resized w)).comp continuous_snd))
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro z
      simp only [clock_zero, H.apply_zero]
      rfl
    · intro z
      change H (clock 1 z, w (resize 1 z)) = H (clock 1 z, y)
      by_cases hz : resize 1 z ∈ Cube.boundary N
      · rw [GenLoop.boundary w _ hz]
      · rw [clock_inner hz, H.apply_one, H.apply_one]
        rfl
    · intro t z hz
      change H (clock t z, resized w z) = F (resized w z)
      exact (congrArg (fun s => H (s, resized w z)) (clock_boundary t hz)).trans (H.apply_zero _)
  exact (move u).trans (move v).symm

omit [Fintype N] in
/-- The hypothesis is an ordinary (unbased) nullhomotopy of the map on the quotient.
The conclusion is equality to a constant in the pointed, relative homotopy relation. -/
theorem loop_null_of_descend [Finite N] [Nonempty N] {x : X} (f : Ω^ N X x)
    (hf : (descend f).Nullhomotopic) : GenLoop.Homotopic f GenLoop.const := by
  let pt : I^N := fun _ => 0
  have hpt : pt ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
  let q : Ω^ N (CubeSphere N) (quotientPoint pt) :=
    ⟨⟨quotientPoint, continuous_quotientPoint⟩, fun _ hy => boundary_eq hy hpt⟩
  have h := post_nullhomotopic q GenLoop.const hf
  have hc : (descend f).comp (ContinuousMap.const (I^N) (quotientPoint pt)) =
      ContinuousMap.const (I^N) x := ContinuousMap.ext fun _ => GenLoop.boundary f _ hpt
  change (descend f).comp q.val |>.HomotopicRel
    ((descend f).comp (ContinuousMap.const (I^N) (quotientPoint pt))) (Cube.boundary N) at h
  rw [hc] at h
  exact h

omit [Fintype N] in
theorem homotopyGroup_subsingleton_of_null [Finite N] [Nonempty N] (x : X)
    (h : ∀ f : C(CubeSphere N, X), f.Nullhomotopic) :
    Subsingleton (HomotopyGroup N X x) := by
  constructor
  rintro ⟨f⟩ ⟨g⟩
  exact Quotient.sound ((loop_null_of_descend f (h _)).trans (loop_null_of_descend g (h _)).symm)

omit [Fintype N] in
theorem homotopyGroup_subsingleton_of_contractible [Finite N] [Nonempty N]
    [ContractibleSpace X] (x : X) :
    Subsingleton (HomotopyGroup N X x) :=
  homotopyGroup_subsingleton_of_null x fun f => (id_nullhomotopic X).comp_left f

end Finite

section Mapping

/-- Postcompose a generalized loop, keeping track of the new basepoint. -/
def mapLoop (p : C(E, X)) {e : E} (g : Ω^ N E e) : Ω^ N X (p e) :=
  ⟨p.comp g.val, fun _ hy => congrArg p (GenLoop.boundary g _ hy)⟩

lemma mapLoop_homotopic (p : C(E, X)) {e : E} {g h : Ω^ N E e}
    (hh : GenLoop.Homotopic g h) : GenLoop.Homotopic (mapLoop p g) (mapLoop p h) :=
  ContinuousMap.HomotopicRel.comp_continuousMap hh p

variable [DecidableEq N]

lemma mapLoop_transAt (p : C(E, X)) {e : E} (i : N) (g h : Ω^ N E e) :
    mapLoop p (GenLoop.transAt i g h) =
      GenLoop.transAt i (mapLoop p g) (mapLoop p h) := by
  apply GenLoop.ext
  intro y
  change p ((GenLoop.transAt i g h) y) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split <;> rfl

/-- The homomorphism on positive homotopy groups induced by a continuous map. -/
def mapHomotopyGroup (N : Type*) [DecidableEq N] [Nonempty N] (p : C(E, X)) (e : E) :
    HomotopyGroup N E e →* HomotopyGroup N X (p e) where
  toFun := Quotient.map (mapLoop p) (fun _ _ h => mapLoop_homotopic p h)
  map_one' := rfl
  map_mul' := by
    rintro ⟨f⟩ ⟨g⟩
    let i := Classical.arbitrary N
    let m : HomotopyGroup N E e → HomotopyGroup N X (p e) :=
      Quotient.map (mapLoop p) (fun _ _ h => mapLoop_homotopic p h)
    exact (congrArg m (HomotopyGroup.mul_spec (i := i) (p := f) (q := g))).trans
      ((congrArg (fun w : Ω^ N X (p e) => (⟦w⟧ : HomotopyGroup N X (p e)))
        (mapLoop_transAt p i g f)).trans
        (HomotopyGroup.mul_spec (i := i) (p := mapLoop p f) (q := mapLoop p g)).symm)
end Mapping

section Cover

variable {p : E → X} (hp : IsCoveringMap p) {e : E}
include hp

/-- Sweep the cube in one coordinate and lift the resulting homotopy.
The final face is constant by connectedness. Its value is fixed by the intersection
with a second face, which is exactly where the dimension assumption enters. -/
theorem liftLoop [Nontrivial N] (f : Ω^ N X (p e)) :
    ∃ g : Ω^ N E e, mapLoop ⟨p, hp.continuous⟩ g = f := by
  classical
  obtain ⟨i, j, hne⟩ := exists_pair_ne N
  let H : C(I × I^N, X) :=
    ⟨fun z => f (Function.update z.2 i z.1), (map_continuous f).comp
      (continuous_snd.update i continuous_fst)⟩
  let F : C(I^N, E) := ContinuousMap.const _ e
  have H0 : ∀ y, H (0, y) = p (F y) := fun y =>
    GenLoop.boundary f _ ⟨i, Or.inl (Function.update_self ..)⟩
  let L := hp.liftHomotopy H F H0
  have hL (t : I) (y : I^N) : p (L (t, y)) = f (Function.update y i t) :=
    congr_fun (hp.liftHomotopy_lifts H F H0) (t, y)
  have hz (y : I^N) : L (0, y) = e := hp.liftHomotopy_zero H F H0 y
  have side (y : I^N) (k : N) (hk : k ≠ i) (hy : y k = 0 ∨ y k = 1) (t : I) :
      L (t, y) = e := by
    have hc (s : I) : p (L (s, y)) = p e := by
      rw [hL]
      exact GenLoop.boundary f _ ⟨k, by rwa [Function.update_of_ne hk]⟩
    exact (hp.const_of_comp (g := fun s : I => L (s, y))
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s t => (hc s).trans (hc t).symm) t 0).trans (hz y)
  have last (y : I^N) : L (1, y) = e := by
    have hc (z : I^N) : p (L (1, z)) = p e :=
      (hL 1 z).trans (GenLoop.boundary f _ ⟨i, Or.inr (Function.update_self ..)⟩)
    exact (hp.const_of_comp (g := fun z : I^N => L (1, z))
      (L.continuous.comp (continuous_const.prodMk continuous_id))
      (fun s t => (hc s).trans (hc t).symm) y (fun _ => 0)).trans
      (side _ j hne.symm (Or.inl rfl) 1)
  let G : C(I^N, E) := ⟨fun y => L (y i, y),
    L.continuous.comp ((continuous_apply i).prodMk continuous_id)⟩
  have hG : ∀ y ∈ Cube.boundary N, G y = e := by
    rintro y ⟨k, hk⟩
    change L (y i, y) = e
    by_cases h : k = i
    · subst k
      rcases hk with h | h
      · rw [h, hz]
      · rw [h, last]
    · exact side y k h hk _
  refine ⟨⟨G, hG⟩, GenLoop.ext _ _ fun y => ?_⟩
  change p (L (y i, y)) = f y
  rw [hL, Function.update_eq_self]

/-- Every covering induces an injection on homotopy groups in positive dimensions. -/
theorem injective_homotopyGroup [DecidableEq N] [Nonempty N] (e : E) :
    Function.Injective (mapHomotopyGroup N ⟨p, hp.continuous⟩ e) := by
  rintro ⟨f⟩ ⟨g⟩ h
  have hm : GenLoop.Homotopic (mapLoop ⟨p, hp.continuous⟩ f)
      (mapLoop ⟨p, hp.continuous⟩ g) := Quotient.exact h
  have hb : (fun _ : N => (0 : I)) ∈ Cube.boundary N :=
    ⟨Classical.arbitrary N, Or.inl rfl⟩
  apply Quotient.sound
  exact (hp.homotopicRel_iff_comp (f₀ := f.val) (f₁ := g.val) (S := Cube.boundary N)
    ⟨_, hb, (GenLoop.boundary f _ hb).trans (GenLoop.boundary g _ hb).symm⟩).mpr hm

theorem surjective_homotopyGroup [DecidableEq N] [Nontrivial N] (e : E) :
    Function.Surjective (mapHomotopyGroup N ⟨p, hp.continuous⟩ e) := by
  rintro ⟨f⟩
  obtain ⟨g, hg⟩ := liftLoop hp f
  refine ⟨⟦g⟧, ?_⟩
  exact congrArg (fun w : Ω^ N X (p e) => (⟦w⟧ : HomotopyGroup N X (p e))) hg

/-- The actual map induced by a covering is an isomorphism in dimensions at least two. -/
def coveringEquiv (hp : IsCoveringMap p) (n : ℕ) (e : E) :
    π_ (n+2) E e ≃* π_ (n+2) X (p e) :=
  MulEquiv.ofBijective (mapHomotopyGroup _ ⟨p, hp.continuous⟩ e)
    ⟨injective_homotopyGroup hp e, surjective_homotopyGroup hp e⟩

end Cover

section Kernel
variable {p : E → X} (hp : IsCoveringMap p) (S : Set X)

/-- The inclusion of a subspace. -/
def incl (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- The pullback of a cover along a subspace inclusion. -/
def projection (hp : IsCoveringMap p) (S : Set X) : C(↑(p ⁻¹' S), S) :=
  ⟨S.restrictPreimage p, (hp.restrictPreimage S).continuous⟩

/-- The pullback cover induces an injective homomorphism on fundamental groups. -/
theorem projection_injective (a : p ⁻¹' S) :
    Function.Injective (FundamentalGroup.map (projection hp S) a) := by
  intro u v h
  have h' : FundamentalGroup.toPath u = FundamentalGroup.toPath v :=
    (hp.restrictPreimage S).injective_path_homotopic_map a a (congrArg FundamentalGroup.toPath h)
  exact congrArg FundamentalGroup.fromPath h'

/-- Every loop in the subspace which is trivial in the ambient space lifts to a loop
in the preimage. This implication does not require the covering space to be simply connected. -/
theorem ker_le_projection_range (a : p ⁻¹' S) :
    (FundamentalGroup.map (incl S) (projection hp S a)).ker ≤
      (FundamentalGroup.map (projection hp S) a).range := by
  rintro ⟨⟨γ⟩⟩ hγ
  let δ : Path (p a.val) (p a.val) := γ.map (incl S).continuous
  have hd : δ.Homotopic (Path.refl (p a.val)) :=
    Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath (MonoidHom.mem_ker.mp hγ))
  let L := hp.liftPath δ.toContinuousMap a.val δ.source
  have hL : p ∘ L = δ := hp.liftPath_lifts δ.toContinuousMap a.val δ.source
  have h0 : L 0 = a.val := hp.liftPath_zero δ.toContinuousMap a.val δ.source
  have h1 : L 1 = a.val :=
    (hp.liftPath_apply_one_eq_of_homotopicRel hd a.val δ.source rfl).trans
      (DFunLike.congr_fun (hp.liftPath_const (e := a.val) rfl) 1)
  have hmem (t : I) : L t ∈ p ⁻¹' S := by
    change p (L t) ∈ S
    rw [show p (L t) = (γ t).val from congr_fun hL t]
    exact (γ t).property
  let up : Path a a :=
    ⟨⟨fun t => ⟨L t, hmem t⟩, L.continuous.subtype_mk _⟩, Subtype.ext h0, Subtype.ext h1⟩
  have hpath : up.map (projection hp S).continuous = γ := by
    ext t
    exact congr_fun hL t
  exact ⟨FundamentalGroup.fromPath (.mk up),
    congrArg (fun q => FundamentalGroup.fromPath (.mk q)) hpath⟩

/-- A loop in the preimage dies under the ambient inclusion when the cover has
simply connected total space. No connectedness assumption is made on the full preimage. -/
theorem projection_range_le_ker [SimplyConnectedSpace E] (a : p ⁻¹' S) :
    (FundamentalGroup.map (projection hp S) a).range ≤
      (FundamentalGroup.map (incl S) (projection hp S a)).ker := by
  rintro _ ⟨⟨⟨γ⟩⟩, rfl⟩
  let δ : Path a.val a.val := γ.map (incl (p ⁻¹' S)).continuous
  have ht : δ.Homotopic (Path.refl a.val) := SimplyConnectedSpace.paths_homotopic ..
  exact congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.mpr (ht.map ⟨p, hp.continuous⟩))
theorem projection_range_eq_ker [SimplyConnectedSpace E] (a : p ⁻¹' S) :
    (FundamentalGroup.map (projection hp S) a).range =
      (FundamentalGroup.map (incl S) (projection hp S a)).ker :=
  le_antisymm (projection_range_le_ker hp S a) (ker_le_projection_range hp S a)

/-- Identify the fundamental group of the inverse image with the inclusion
kernel, as used in the proof of Corollary C of the Whitehead preprint. -/
def kernelEquiv [SimplyConnectedSpace E] (hp : IsCoveringMap p) (S : Set X) (a : p ⁻¹' S) :
    FundamentalGroup (p ⁻¹' S : Set E) a ≃*
      (FundamentalGroup.map (incl S) (projection hp S a)).ker :=
  (MonoidHom.ofInjective (projection_injective hp S a)).trans
    (MulEquiv.subgroupCongr (projection_range_eq_ker hp S a))

end Kernel


section Groups

/-- Each nontrivial finitely generated subgroup surjects onto the infinite cyclic group. -/
def LocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Nontrivial H → ∃ q : H →* Multiplicative ℤ, Function.Surjective q

theorem LocallyIndicable.of_injective {G G' : Type*} [Group G] [Group G']
    (h : LocallyIndicable G') (f : G →* G') (hf : Function.Injective f) :
    LocallyIndicable G := by
  intro H hfg hnt
  let e := H.equivMapOfInjective f hf
  let : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hfg
  have fg : (H.map f).FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective)
  obtain ⟨a, b, hab⟩ := exists_pair_ne H
  have nt : Nontrivial (H.map f) := ⟨e a, e b, fun h => hab (e.injective h)⟩
  obtain ⟨q, hq⟩ := h _ fg nt
  exact ⟨q.comp e.toMonoidHom, hq.comp e.surjective⟩

theorem locallyIndicable_kernel [SimplyConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    (S : Set X) (a : p ⁻¹' S) (h : LocallyIndicable (FundamentalGroup (p ⁻¹' S : Set E) a)) :
    LocallyIndicable (FundamentalGroup.map (incl S) (projection hp S a)).ker :=
  h.of_injective (kernelEquiv hp S a).symm.toMonoidHom (kernelEquiv hp S a).symm.injective

end Groups


/-- A freely nullhomotopic map kills the fundamental group, including when its
nullhomotopy moves the basepoint. -/
theorem fundamentalGroup_map_eq_one {F : C(Y, X)} (hF : F.Nullhomotopic) (y : Y)
    (g : FundamentalGroup Y y) : FundamentalGroup.map F y g = 1 := by
  obtain ⟨⟨γ⟩⟩ := g
  let u := (genLoopEquivOfUnique (Fin 1) (x := y)).symm γ
  obtain ⟨H⟩ := post_nullhomotopic u GenLoop.const hF
  have hh : (γ.map F.continuous).Homotopic (Path.refl (F y)) := by
    refine ⟨{ toFun := fun p => H (p.1, fun _ => p.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))
              map_zero_left := fun t => H.apply_zero (fun _ => t)
              map_one_left := fun t => H.apply_one (fun _ => t)
              prop' := ?_ }⟩
    intro t z hz
    exact H.eq_fst t (show (fun _ => z) ∈ Cube.boundary (Fin 1) from ⟨0, hz⟩)
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hh)


section Towers
universe u

/-- Dimension at most two, read from the cells in a mathlib CW structure. -/
def DimLETwo (C : Set X) [CWComplex C] : Prop :=
  ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)

theorem DimLETwo.subcomplex [T2Space X] {C : Set X} [CWComplex C] (h : DimLETwo C)
    (S : CWComplex.Subcomplex C) : DimLETwo (S : Set X) := by
  intro n hn
  exact ⟨fun j => (h n hn).false j.val⟩

/-- A stage remembers its ambient space, so subcomplexes retain their actual cells. -/
structure Stage where
  /-- The ambient topological space supporting the stage. -/
  ambient : Type u
  [top : TopologicalSpace ambient]
  [sep : T2Space ambient]
  /-- The subset of the ambient space occupied by the stage. -/
  carrier : Set ambient
  [cw : CWComplex carrier]
  dim : DimLETwo carrier

attribute [instance] Stage.top Stage.sep Stage.cw

/-- A genuine subcomplex stage. -/
def Stage.sub (B : Stage) (S : CWComplex.Subcomplex B.carrier) : Stage :=
  { ambient := B.ambient, carrier := (S : Set B.ambient), dim := B.dim.subcomplex S }

/-- The inclusion of a CW subcomplex into a stage. -/
def Stage.embedding (B : Stage) (S : CWComplex.Subcomplex B.carrier) :
    C((B.sub S).carrier, B.carrier) :=
  ⟨Set.inclusion S.subset_complex, continuous_inclusion S.subset_complex⟩

/-- The open cell regarded as a subset of the stage carrier. -/
def Stage.cell (B : Stage) {n : ℕ} (j : RelCWComplex.cell B.carrier n) : Set B.carrier :=
  {x | x.val ∈ CWComplex.openCell (C := B.carrier) n j}

/-- For a cover, each open cell upstairs must project homeomorphically onto a base cell. -/
def RespectsCells (A B : Stage) (p : C(A.carrier, B.carrier)) : Prop :=
  ∀ n (j : RelCWComplex.cell A.carrier n), ∃ k : RelCWComplex.cell B.carrier n,
    ∃ e : (A.cell j) ≃ₜ (B.cell k), ∀ z, (e z).val = p z.val

/-- A free, fiberwise transitive action by integer deck transformations. -/
def CyclicCover (p : C(E, X)) : Prop :=
  IsCoveringMap p ∧ Function.Surjective p ∧ PathConnectedSpace E ∧
  ∃ D : ℤ → (E ≃ₜ E), (∀ a, D 0 a = a) ∧
    (∀ m n a, D (m+n) a = D m (D n a)) ∧ (∀ n a, p (D n a) = p a) ∧
    ∀ a b, p a = p b → ∃! n, D n a = b

/-- Finite composites of subcomplex inclusions and cellwise infinite cyclic coverings. -/
inductive Tower : (A B : Stage.{u}) → C(A.carrier, B.carrier) → Prop
  | id (A) : Tower A A (ContinuousMap.id _)
  | sub (B : Stage.{u}) (S : CWComplex.Subcomplex B.carrier) :
      Tower (B.sub S) B (B.embedding S)
  | cover (A B : Stage.{u}) (p : C(A.carrier,B.carrier))
      (hp : CyclicCover p) (hc : RespectsCells A B p) : Tower A B p
  | comp {A B C : Stage.{u}} {p : C(A.carrier,B.carrier)} {q : C(B.carrier,C.carrier)}
      (hp : Tower A B p) (hq : Tower B C q) : Tower A C (q.comp p)

/-- The Euler inequality is expressed using the three actual cell counts. -/
def PositiveTop (A : Stage) : Prop :=
  CWComplex.Finite A.carrier ∧ ConnectedSpace A.carrier ∧
  Nat.card (RelCWComplex.cell A.carrier 1) <
    Nat.card (RelCWComplex.cell A.carrier 0) + Nat.card (RelCWComplex.cell A.carrier 2)

/-- Contractibility of positive-Euler-characteristic finite stages over a specified base. -/
def PositiveTowerCriterion (B : Stage.{u}) : Prop :=
  ∀ (A : Stage.{u}) (q : C(A.carrier,B.carrier)), Tower A B q → PositiveTop A →
    ContractibleSpace A.carrier

/-- Factorization up to homotopy through a finite tower stage of positive Euler characteristic. -/
def Factors {P : Type*} [TopologicalSpace P] (B : Stage.{u}) (f : C(P, B.carrier)) : Prop :=
  ∃ (A : Stage.{u}) (g : C(P,A.carrier)) (q : C(A.carrier,B.carrier)),
    Tower A B q ∧ PositiveTop A ∧ f.Homotopic (q.comp g)

theorem Factors.null {P : Type*} [TopologicalSpace P] {B : Stage} {f : C(P, B.carrier)}
    (hf : Factors B f) (ht : PositiveTowerCriterion B) : f.Nullhomotopic := by
  obtain ⟨A, g, q, hq, ha, h⟩ := hf
  let : ContractibleSpace A.carrier := ht A q hq ha
  obtain ⟨x, hx⟩ := ((id_nullhomotopic A.carrier).comp_left g).comp_right q
  exact ⟨x, h.trans hx⟩

/-- Higher homotopy vanishing, without assuming the existence of a universal cover. -/
def Aspherical (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (n : ℕ), Subsingleton (π_ (n+2) X x)

/-- A positive finite tower factorization for maps from each cubical sphere.
The tower stages have dimension at most two. -/
def SphereFactorizations (B : Stage) : Prop :=
  ∀ (n : ℕ) (f : C(CubeSphere (Fin (n+2)),B.carrier)), Factors B f

theorem aspherical_of_towers (B : Stage) (ht : PositiveTowerCriterion B)
    (hl : SphereFactorizations B) : Aspherical B.carrier :=
  fun x n => homotopyGroup_subsingleton_of_null x fun f => (hl n f).null ht

theorem piTwo_of_towers (B : Stage) (ht : PositiveTowerCriterion B)
    (hl : ∀ f : C(CubeSphere (Fin 2),B.carrier), Factors B f) (x : B.carrier) :
    Subsingleton (π_ 2 B.carrier x) :=
  homotopyGroup_subsingleton_of_null x fun f => (hl f).null ht



/-- Existence of an infinite cyclic quotient. -/
def MapsOntoZ (G : Type*) [Group G] : Prop :=
  ∃ q : G →* Multiplicative ℤ, Function.Surjective q

/-- Tower factorization for finite connected sources whose fundamental group has no ℤ quotient. -/
def FiniteFactorizations (B : Stage.{u}) : Prop :=
  ∀ (P : Stage.{u}) (_ : CWComplex.Finite P.carrier) (_ : ConnectedSpace P.carrier)
    (a : P.carrier), ¬ MapsOntoZ (FundamentalGroup P.carrier a) →
    ∀ f : C(P.carrier,B.carrier), Factors B f

/-- Finite test complexes realizing the subgroups used in the proof of
Corollary B. The image of the induced map on fundamental groups is exactly
the selected subgroup. -/
def FiniteRealizations (B : Stage.{u}) : Prop :=
  ∀ (x : B.carrier) (H : Subgroup (FundamentalGroup B.carrier x)),
    H.FG → ¬ MapsOntoZ H →
    ∃ (P : Stage.{u}) (_ : CWComplex.Finite P.carrier) (_ : ConnectedSpace P.carrier)
      (a : P.carrier) (f : C(P.carrier,B.carrier)) (h : f a = x),
      ¬ MapsOntoZ (FundamentalGroup P.carrier a) ∧ (FundamentalGroup.mapOfEq f h).range = H

theorem fundamentalGroup_mapOfEq_eq_one {F : C(Y, X)} (hF : F.Nullhomotopic)
    {y : Y} {x : X} (he : F y = x) (g : FundamentalGroup Y y) :
    FundamentalGroup.mapOfEq F he g = 1 := by
  subst x
  obtain ⟨⟨γ⟩⟩ := g
  change FundamentalGroup.mapOfEq F rfl (FundamentalGroup.fromPath (.mk γ)) = 1
  rw [FundamentalGroup.mapOfEq_apply]
  exact fundamentalGroup_map_eq_one hF y (FundamentalGroup.fromPath (.mk γ))

theorem locallyIndicable_of_towers (B : Stage) (ht : PositiveTowerCriterion B)
    (hl : FiniteFactorizations B) (hr : FiniteRealizations B) (x : B.carrier) :
    LocallyIndicable (FundamentalGroup B.carrier x) := by
  intro H hfg hnt
  by_contra hn
  obtain ⟨P, hf, hc, a, g, hg, hp, him⟩ := hr x H hfg hn
  have hnull := (hl P hf hc a hp g).null ht
  have one (u : H) : u.val = 1 := by
    have hu : u.val ∈ (FundamentalGroup.mapOfEq g hg).range := him.symm ▸ u.property
    obtain ⟨z, hz⟩ := hu
    exact hz.symm.trans (fundamentalGroup_mapOfEq_eq_one hnull hg z)
  obtain ⟨v, w, hvw⟩ := exists_pair_ne H
  exact hvw (Subtype.ext ((one v).trans (one w).symm))

end Towers

section Transfer
variable {p : E → X}

/-- Descent of asphericity through any surjective covering. -/
theorem aspherical_of_covering (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hE : Aspherical E) : Aspherical X := by
  intro x n
  obtain ⟨e, rfl⟩ := hs x
  let := hE e n
  exact (coveringEquiv hp n e).surjective.subsingleton

/-- The covering transfer used in the proof of Corollary C, extended to
arbitrary subspaces and stated at each base point of the preimage. -/
theorem transfer [SimplyConnectedSpace E] (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (S : Set X) (ha : Aspherical (p ⁻¹' S : Set E))
    (hi : ∀ a : p ⁻¹' S, LocallyIndicable (FundamentalGroup (p ⁻¹' S : Set E) a)) :
    Aspherical S ∧ ∀ x : S, LocallyIndicable (FundamentalGroup.map (incl S) x).ker := by
  have hsur : Function.Surjective (projection hp S) := by
    rintro ⟨x, hx⟩
    obtain ⟨e, rfl⟩ := hs x
    exact ⟨⟨e,hx⟩, rfl⟩
  refine ⟨aspherical_of_covering (hp.restrictPreimage S) hsur ha, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := hsur x
  exact locallyIndicable_kernel hp S a (hi a)

end Transfer


section Subcomplexes
universe u

/-- Bundle the CW structure induced on a subcomplex. -/
def subspaceStage {E : Type u} [TopologicalSpace E] [T2Space E]
    [CWComplex (Set.univ : Set E)] (dimE : DimLETwo (Set.univ : Set E))
    (T : CWComplex.Subcomplex (Set.univ : Set E)) : Stage.{u} :=
  { ambient := E, carrier := (T : Set E), dim := dimE.subcomplex T }

/-- Explicit remaining geometric inputs for a CW subcomplex of a contractible ambient
two-complex. The last two fields are needed only for local indicability. -/
structure GeometricInputs (B : Stage) : Prop where
  positive : PositiveTowerCriterion B
  spheres : SphereFactorizations B
  finiteTests : FiniteFactorizations B
  presentations : FiniteRealizations B

theorem GeometricInputs.conclusion {B : Stage} (h : GeometricInputs B) :
    Aspherical B.carrier ∧
      ∀ a : B.carrier, LocallyIndicable (FundamentalGroup B.carrier a) :=
  ⟨aspherical_of_towers B h.positive h.spheres,
    locallyIndicable_of_towers B h.positive h.finiteTests h.presentations⟩

/-- The subcomplex form of the remaining geometric claims. -/
def SubcomplexOfContractibleInputs : Prop :=
  ∀ (E : Type u) [TopologicalSpace E] [T2Space E] [CWComplex (Set.univ : Set E)]
    [ContractibleSpace E] (hE : DimLETwo (Set.univ : Set E))
    (T : CWComplex.Subcomplex (Set.univ : Set E)), GeometricInputs (subspaceStage hE T)

/-- Transfer the geometric conclusions from a lifted subcomplex of a
contractible cover to the base subcomplex and its inclusion kernel. -/
theorem corollary_1_2 {X : Type*} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
    {E : Type u} [TopologicalSpace E] [T2Space E] [CWComplex (Set.univ : Set E)]
    [ContractibleSpace E] {p : E → X} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hE : DimLETwo (Set.univ : Set E)) (S : CWComplex.Subcomplex (Set.univ : Set X))
    (T : CWComplex.Subcomplex (Set.univ : Set E)) (lifted : (T : Set E) = p ⁻¹' (S : Set X))
    (h : SubcomplexOfContractibleInputs.{u}) :
    Aspherical (S : Set X) ∧ ∀ x : (S : Set X),
      LocallyIndicable (FundamentalGroup.map (incl (S : Set X)) x).ker := by
  have hc : Aspherical (T : Set E) ∧ ∀ a : (T : Set E),
      LocallyIndicable (FundamentalGroup (T : Set E) a) := (h E hE T).conclusion
  rw [lifted] at hc
  exact transfer hp hs S hc.1 hc.2

end Subcomplexes
end CyclicTowers.Topology
