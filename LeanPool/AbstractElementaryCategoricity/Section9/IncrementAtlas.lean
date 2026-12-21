/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.IncrementCharts
public import LeanPool.AbstractElementaryCategoricity.Section9.ProjectionComparison

/-! # Increment atlas -/

@[expose] public section

namespace AEC.CubeScheme

universe u

open FirstOrder Cardinal Doubling

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {C : CubeScheme K n}
  {p : StationaryPrescription K _ C.W} {V : WorkingScheme K (cubeShape n).doubled}

/-- Fixed simultaneous pair charts and the positional arrow test of Section 8. -/
structure IncrementAtlas (C : CubeScheme K n) (p : StationaryPrescription K _ C.W)
    (V : WorkingScheme K (cubeShape n).doubled) where
  levels : EligibleSubclass C.W.eligible V.eligible
  /-- The increment chart assigned to each eligible object in the source scheme. -/
  atObj : ∀ {μ} (hμ : μ ∈ V.eligible) (A : V.Object μ hμ),
    PairChart C p (levels.1 hμ) (V.asSystem hμ A)
  law : ∀ {μ ν} {hμ : μ ∈ V.eligible} {hν : ν ∈ V.eligible}
    (A : V.Object μ hμ) (B : V.Object ν hν) (f : SystemArrow K _ (V.asSystem hμ A)
      (V.asSystem hν B)),
    V.permitted A B f ↔ (atObj hμ A).Matches (atObj hν B) f

namespace IncrementAtlas

variable (H : IncrementAtlas C p V)

/-- The vertex of the doubled scheme in the selected layer. -/
noncomputable def side (b : Bool) (v : (cubeShape.{u} n).Vertex) : Doubling.Vertex n :=
  if b then .inr v else .inl v

/-- Read a doubled vertex as the corresponding face of the enlarged cube. -/
theorem side_face (b : Bool) (s : Set (Fin n)) :
    (doubledFaceEquiv.{u} n (side b ⟨s⟩)).down = layerFace b s := by cases b <;> rfl

variable {μ ν : Cardinal.{u}} {hμ : μ ∈ V.eligible} {hν : ν ∈ V.eligible}

/-- Select the base or upper object of an increment chart. -/
def obj (b : Bool) (A : V.Object μ hμ) : C.W.Object μ (H.levels.1 hμ) :=
  if b then (H.atObj hμ A).upper else (H.atObj hμ A).lower

/-- Identify the enlarged-cube vertex with its chart on the selected layer. -/
noncomputable def iso (b : Bool) (A : V.Object μ hμ) (v : (cubeShape n).Vertex) :
    ((system (V.asSystem hμ A)).obj (doubledFaceEquiv n (side b v))).carrier ≃[K.τ]
      ((C.W.asSystem _ (H.obj b A)).obj v).carrier := by
  let c := H.atObj hμ A
  cases b <;> exact (infra79sVertexEquiv c.chart c.bij _).comp (readVertex _ _)

/-- Select the base or upper system arrow of a marked arrow. -/
def leg {A : V.Object μ hμ} {B : V.Object ν hν}
    (a : MarkedArrow K _ C.W p (H.atObj hμ A).pair (H.atObj hν B).pair) (b : Bool) :
    SystemArrow K _ (C.W.asSystem _ (H.obj b A)) (C.W.asSystem _ (H.obj b B)) := by
  cases b
  · exact a.onX
  · exact a.onY

/-- The selected leg commutes with the chart isomorphisms. -/
theorem leg_comm {A : V.Object μ hμ} {B : V.Object ν hν}
    (f : SystemArrow K _ (system (V.asSystem hμ A)) (system (V.asSystem hν B)))
    (a : MarkedArrow K _ C.W p (H.atObj hμ A).pair (H.atObj hν B).pair)
    (sq : (H.atObj hμ A).chart.comp a.asDoubled = (drop f).comp (H.atObj hν B).chart)
    (b : Bool) (v x) :
    (H.leg a b).onVertex v (H.iso b A v x) =
      H.iso b B v (f.onVertex (doubledFaceEquiv n (side b v)) x) := by
  let z := side b v
  have eq := DFunLike.congr_fun (congrArg (fun g => g.onVertex z) sq) (readVertex _ z x)
  have back := read_arrow (drop f) z x
  rw [arrow_drop] at back
  have res := eq.trans (congrArg ((H.atObj hν B).chart.onVertex z) back.symm)
  cases b <;> exact res

/-- Build the higher-dimensional cube scheme from the increment atlas and its distinguished data. -/
noncomputable def cube (dd : DistinguishedData (scheme V)) : CubeScheme K (n + 1) where
  W := scheme V
  markData := dd
  edge_refl := by
    intro μ hμ A s
    let c := H.atObj hμ A
    let z := (doubledFaceEquiv n).symm ⟨s⟩
    ext x
    apply (c.chart.onVertex z).injective
    have a := DFunLike.congr_fun (edge_comm c.chart (i := z) (j := z) Set.Subset.rfl) x
    exact a.trans (DFunLike.congr_fun (Doubling.edge_refl c.pair z) _)
  edge_trans := by
    intro μ hμ A s t r h g
    let c := H.atObj hμ A
    let i := (doubledFaceEquiv n).symm ⟨s⟩
    let j := (doubledFaceEquiv n).symm ⟨t⟩
    let k := (doubledFaceEquiv n).symm ⟨r⟩
    have u : Includes i j := decode_subset (s := ⟨s⟩) (t := ⟨t⟩) h
    have v : Includes j k := decode_subset (s := ⟨t⟩) (t := ⟨r⟩) g
    ext x
    apply (c.chart.onVertex k).injective
    have hj := DFunLike.congr_fun (edge_comm c.chart u) x
    have hk := DFunLike.congr_fun (edge_comm c.chart v) (edge _ u x)
    exact (DFunLike.congr_fun (edge_comm c.chart (i := i) (j := k) (u.trans v)) x).trans
      ((DFunLike.congr_fun (Doubling.edge_trans c.pair u v) _).trans
        ((congrArg (edge c.pair.asDoubled v) hj.symm).trans hk.symm))

/-- Read a lower-dimensional layer of the cube defined by the atlas. -/
noncomputable def layer (dd : DistinguishedData (scheme V)) (b : Bool) : Layer (H.cube dd) C b where
  vmap v := doubledFaceEquiv n (side b v)
  levels := fun hμ => H.levels.1 hμ
  obj := H.obj b
  iso := H.iso b
  arr A B f hf := H.leg ((H.law A B (drop f)).mp hf).choose b
  arr_permitted := by
    intro μ ν hμ hν A B f hf
    let a := ((H.law A B (drop f)).mp hf).choose
    cases b
    · exact a.onX_arrow
    · exact a.onY_arrow
  arr_comm A B f hf := H.leg_comm f _ ((H.law A B (drop f)).mp hf).choose_spec.2 b
  face := side_face b
  edge := by
    intro μ hμ A s t h x
    let i := side b (⟨s⟩ : (cubeShape.{u} n).Vertex)
    let j := side b (⟨t⟩ : (cubeShape.{u} n).Vertex)
    have h' : Includes i j := by
      change (doubledFaceEquiv n (side b ⟨s⟩)).down ⊆ (doubledFaceEquiv n (side b ⟨t⟩)).down
      rw [side_face, side_face]
      cases b
      · exact Set.image_mono h
      · exact Set.insert_subset_insert (Set.image_mono h)
    let c := H.atObj hμ A
    have a := read_edge (V.asSystem hμ A) h' x
    have d := DFunLike.congr_fun (edge_comm c.chart h') (readVertex _ i x)
    have res := (congrArg (c.chart.onVertex j) a).trans d
    cases b <;> exact res

/-- Extract the marked-axis data of an object in the cube defined by the atlas. -/
noncomputable def axis (dd : DistinguishedData (scheme V)) (A : V.Object μ hμ) :
    AxisMark (H.layer dd false) (H.layer dd true) p A where
  incl := (H.atObj hμ A).incl
  permitted := (H.atObj hμ A).perm
  mark := (H.atObj hμ A).mark
  realizes := (H.atObj hμ A).realizes
  dominated := (H.atObj hμ A).dominated
  vertical := by
    intro s x
    let i : (cubeShape.{u} n).Vertex := ⟨s⟩
    have h : Includes (.inl i) (.inr i) := Set.subset_insert ..
    let c := H.atObj hμ A
    have a := read_edge (V.asSystem hμ A) h x
    have d := DFunLike.congr_fun (edge_comm c.chart h) (readVertex _ (.inl i) x)
    exact ((congrArg (c.chart.onVertex (.inr i)) a).trans d).trans
      (DFunLike.congr_fun (C.edge_refl _ c.upper s) _)

/-- Give the two inherited lists disjoint labels and give each new tuple position
its own label, even when two positions have the same occurrence. -/
noncomputable def marks : DistinguishedData (scheme V) :=
  let d := DistinguishedData.none (scheme V)
  let L := H.layer d false
  let U := H.layer d true
  { Label := C.markData.Label ⊕ C.markData.Label ⊕ Fin p.n
    idx := fun A => C.markData.idx (L.obj A) ⊕ C.markData.idx (U.obj A) ⊕ (p.assign _ (L.obj A)).idx
    dat := fun A => Sum.elim (fun i => L.pullOcc A (C.markData.dat _ i))
      (Sum.elim (fun i => U.pullOcc A (C.markData.dat _ i)) (fun i =>
        U.pullOcc A ((H.axis d A).mark i)))
    lab := fun A => Sum.map (C.markData.lab (L.obj A))
      (Sum.map (C.markData.lab (U.obj A)) (p.arity _ (L.obj A))) }

private theorem square_of_legs {A : V.Object μ hμ} {B : V.Object ν hν}
    (f : SystemArrow K _ (system (V.asSystem hμ A)) (system (V.asSystem hν B)))
    (a : MarkedArrow K _ C.W p (H.atObj hμ A).pair (H.atObj hν B).pair)
    (matchLeg : ∀ b v x, (H.leg a b).onVertex v (H.iso b A v x) =
      H.iso b B v (f.onVertex (doubledFaceEquiv n (side b v)) x)) :
    (H.atObj hμ A).chart.comp a.asDoubled = (drop f).comp (H.atObj hν B).chart := by
  apply SystemArrow.ext
  intro z
  ext y
  obtain ⟨x, rfl⟩ := (readVertex _ z).surjective y
  have eq := read_arrow (drop f) z x
  rw [arrow_drop] at eq
  apply Eq.trans _ (congrArg ((H.atObj hν B).chart.onVertex z) eq)
  rcases z with v | v
  · exact matchLeg false v x
  · exact matchLeg true v x

/-- Extend a *specified* lower isomorphism by conjugating the marked-pair extension
through the same two charts used to define the projection on all arrows. -/
private theorem comparison (dd : DistinguishedData (scheme V)) (pkg : IsWorkingPackage V)
    (isoV : ComponentwiseIso V)
    (extendIso : ∀ {κ} {hκ : κ ∈ V.eligible} (A B : V.Object κ hκ)
      (e : SystemArrow K _ (C.W.asSystem _ (H.atObj hκ A).lower)
        (C.W.asSystem _ (H.atObj hκ B).lower)),
      C.W.IsStructIso (H.atObj hκ A).lower (H.atObj hκ B).lower e →
      ∃ a : MarkedArrow K _ C.W p (H.atObj hκ A).pair (H.atObj hκ B).pair, a.onX = e ∧
        a.markMap = (p.arity _ (H.atObj hκ A).lower).trans (p.arity _ (H.atObj hκ B).lower).symm ∧
        ∀ v, Function.Bijective (a.onY.onVertex v)) :
    (H.layer dd false).toSchemeProjection.Comparison := by
  let L := H.layer dd false
  apply L.toSchemeProjection.comparison_of_iso_lifting (Doubling.package V pkg) L.vmap_injective
  intro μ hμ A B e he
  let c := H.atObj hμ A
  let d := H.atObj hμ B
  obtain ⟨a, ha, pos, bijY⟩ := extendIso A B e he
  let inv := infra79sInvArrow d.chart d.bij
  let f := c.chart.comp (a.asDoubled.comp inv)
  have sq : c.chart.comp a.asDoubled = f.comp d.chart := by
    apply SystemArrow.ext
    intro v
    ext x
    exact (infra_79s_invArrow_right d.chart d.bij v _).symm
  have hf : V.permitted A B f := (H.law A B f).2 ⟨a, pos, sq⟩
  have bij (v) : Function.Bijective (a.asDoubled.onVertex v) := by
    rcases v with v | v
    · change Function.Bijective (a.onX.onVertex v)
      rw [ha]
      exact C.W.isStructIso_bijective _ _ e he v
    · exact bijY v
  have hi : V.IsStructIso A B f := (isoV _ _ _).2 ⟨hf, fun v =>
    ((infra79sVertexEquiv d.chart d.bij v).symm.bijective.comp (bij v)).comp (c.bij v)⟩
  have hi' : (H.cube dd).W.IsStructIso A B (arrow f) :=
    (congrArg (V.IsStructIso A B) (drop_arrow f)).mpr hi
  refine ⟨arrow f, hi', ?_⟩
  apply SystemArrow.ext
  intro v
  ext y
  obtain ⟨x, rfl⟩ := (L.iso A v).surjective y
  have sq' : c.chart.comp a.asDoubled = (drop (arrow f)).comp d.chart :=
    by rw [drop_arrow]; exact sq
  exact (L.arr_comm A B (arrow f) _ v x).trans ((H.leg_comm (arrow f) a sq' false v x).symm.trans
    (DFunLike.congr_fun (congrArg (fun g => g.onVertex v) ha) _))

/-- Geometric successor assembly. Only the same-level Lemma 8.2 extension of a given
base isomorphism is needed, both for coverage and for mixed-level diagram comparison. -/
theorem exists_increment (pkg : IsWorkingPackage V) (isoV : ComponentwiseIso V)
    (ext : ∀ (M N : MarkedPair K _ C.W p), M.μ ∈ V.eligible → M.μ = N.μ →
      ∀ e : SystemArrow K _ (C.W.asSystem M.hμ M.X) (C.W.asSystem N.hμ N.X),
      C.W.permitted M.X N.X e → (∀ v, Function.Bijective (e.onVertex v)) →
      ∃ a : MarkedArrow K _ C.W p M N, a.onX = e ∧
        a.markMap = M.realEq.trans (((p.arity _ M.X).trans (p.arity _ N.X).symm).trans
          N.realEq.symm) ∧
        ∀ v, Function.Bijective (a.onY.onVertex v)) :
    Nonempty (Increment C (H.cube H.marks) p) := by
  let d := H.marks
  let L := H.layer d false
  let U := H.layer d true
  refine ⟨{ levels := H.levels, lower := L, upper := U,
            lower_comparison := H.comparison d pkg isoV ?_,
            axis := H.axis d, covers := ?_, arrows := ?_,
            markLabel := id, markLabel_injective := Function.injective_id,
            markIdx := fun _ => Equiv.refl _, mark_lower := fun _ _ => ⟨rfl, rfl⟩,
            mark_upper := fun _ _ => ⟨rfl, rfl⟩, mark_axis := fun _ _ => ⟨rfl, rfl⟩ }⟩
  · intro μ hμ A B e he
    obtain ⟨a, hX, hpos, hY⟩ := ext (H.atObj hμ A).pair (H.atObj hμ B).pair hμ rfl e
      (C.W.structural_iso _ _ _ he) (C.W.isStructIso_bijective _ _ _ he)
    exact ⟨a, hX, hpos, hY⟩
  · intro M hμ
    obtain ⟨N⟩ := pkg.presentations.exists_data
    let I := M.μ.ord.ToType
    have hI : #I = M.μ := Cardinal.mk_ord_toType _
    have : Nonempty I := Cardinal.mk_ne_zero_iff.mp
      (hI.trans_ne (aleph0_pos.trans_le (V.eligible_infinite _ hμ)).ne')
    let A := N.pres hμ I hI
    let P := (H.atObj hμ A).pair
    have hb : #PEmpty.{u + 1} < M.μ := by
      rw [mk_eq_zero]
      exact aleph0_pos.trans_le (V.eligible_infinite _ hμ)
    obtain ⟨e, he, _⟩ := (C.W.diagram_iso M.X P.X _ _ hb).mp (C.W.diagram_empty M.X P.X)
    have be := C.W.isStructIso_bijective _ _ e he
    obtain ⟨a, hX, hpos, hY⟩ := ext M P hμ rfl e (C.W.structural_iso _ _ _ he) be
    exact ⟨A, a, hpos, fun v => hX ▸ be v, hY⟩
  · intro μ ν hμ hν A B f
    constructor
    · intro hf
      obtain ⟨a, hp, sq⟩ := (H.law A B (drop f)).mp hf
      exact ⟨a, hp, H.leg_comm f a sq false, H.leg_comm f a sq true⟩
    · rintro ⟨a, hp, hl, hu⟩
      apply (H.law A B (drop f)).mpr
      exact ⟨a, hp, H.square_of_legs f a (by
        intro b
        cases b
        · exact hl
        · exact hu)⟩

end IncrementAtlas
end AEC.CubeScheme
