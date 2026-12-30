/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledRank
public import LeanPool.AbstractElementaryCategoricity.Section11.Repiece
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Pres

/-!
# Enlarged tiles and simultaneous gains (Proposition 11.6(1), (3))

aec.tex 4420: "To obtain simultaneous gains, enlarge all tiles with µ fresh points and, if desired,
enlarge the buffers. For a particular active t, begin the strict-growth argument over the order
containing the old t-tile, all enlarged proper-lower tiles, all enlarged buffers, and the initial
data. This base contains X_t and all proper lower vertices of Y. Adjoining the fresh points of the
t-tile yields µ independent points over that larger base."

- `independent_gains`: a sequence escaping successive closed sets that contain a base is
  independent over the base (the strict-growth count of aec.tex 4416 and 4420).
- `TiledOrders.enlarge d`: every tile `T_t` followed by a second copy of itself, the `µ` fresh
  points; the buffers are not enlarged ("if desired"). `TiledOrders.enlargeEmb` includes the old
  tiles.
- `TiledPresentation.tiledMap_mem_cutPoints`: a cut of `I'_t` keeping the image of the old `t`-tile
  contains the image of `P(X_t)` ("This base contains X_t").
- `GeometricSystem.IsPointed.repiece` and `PointedSystemEmb.toGeometricArrow`: re-pieced pointed
  systems (Lemma 11.4) and piece-carrying arrows (Theorem 10.5).
-/

@[expose] public section

namespace AEC
universe u
open FirstOrder Cardinal

/-- A sequence that escapes successive closed sets containing the base and all earlier
entries is independent after contraction by the base. Only finite subfamilies need induction. -/
theorem independent_gains {α ι : Type u} [LinearOrder ι] (M : Matroid α) [M.Finitary]
    (C : Set α) (x : ι → α) (F : ι → Set α) (base : ∀ i, C ⊆ F i)
    (closed : ∀ i, M.closure (F i) ⊆ F i) (ground : ∀ i, x i ∈ M.E)
    (prior : ∀ {j i}, j < i → x j ∈ F i) (fresh : ∀ i, x i ∉ F i) :
    Function.Injective x ∧ (M.contract C).Indep (Set.range x) := by
  classical
  have inj : Function.Injective x := by
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (fresh j (eq ▸ prior h)).elim
    · exact h
    · exact (fresh i (eq.symm ▸ prior h)).elim
  have fin (s : Finset ι) : (M.contract C).Indep (x '' (s : Set ι)) := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert i s lt ih =>
      have hF : x '' (s : Set ι) ⊆ F i := by
        rintro _ ⟨j, hj, rfl⟩
        exact prior (lt j hj)
      rw [Finset.coe_insert, Set.image_insert_eq, ih.insert_indep_iff_of_notMem
        (fun h => fresh i (hF h)), Matroid.contract_ground, Matroid.contract_closure_eq]
      exact ⟨⟨ground i, fun h => fresh i (base i h)⟩, fun h =>
        fresh i (closed i (M.closure_subset_closure (Set.union_subset hF (base i)) h.1))⟩
  refine ⟨inj, Matroid.indep_of_forall_finite_subset_indep _ fun S hS hs => ?_⟩
  obtain ⟨s, eq⟩ := (hs.preimage inj.injOn).exists_finset_coe
  simpa only [eq, Set.image_preimage_eq_of_subset hS] using fin s

namespace TiledOrders

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ}

/-- Every tile followed by `µ` fresh points, a second copy of the tile; the buffers are unchanged
(aec.tex 4420 "enlarge all tiles with µ fresh points and, if desired, enlarge the buffers"). -/
def enlarge (d : TiledOrders J₀ σ) : TiledOrders J₀ σ where
  tile i := d.tile i ⊕ₗ d.tile i
  buffer := d.buffer
  tileOrder _ := inferInstance
  bufferOrder := d.bufferOrder

/-- An old point of an enlarged tile. -/
def oldPt (d : TiledOrders J₀ σ) (i : SlotLabel σ) (x : d.tile i) : d.enlarge.tile i :=
  toLex (Sum.inl x)

/-- A fresh point of an enlarged tile. -/
def freshPt (d : TiledOrders J₀ σ) (i : SlotLabel σ) (y : d.tile i) : d.enlarge.tile i :=
  toLex (Sum.inr y)

omit [LinearOrder J₀] in
theorem oldPt_ne_freshPt (d : TiledOrders J₀ σ) (i : SlotLabel σ) (x y : d.tile i) :
    d.oldPt i x ≠ d.freshPt i y := fun h => Sum.inl_ne_inr (toLex.injective h)

omit [LinearOrder J₀] in
theorem freshPt_injective (d : TiledOrders J₀ σ) (i : SlotLabel σ) :
    Function.Injective (d.freshPt i) := fun _ _ h => Sum.inr_injective (toLex.injective h)

/-- The inclusion of the old tiles and buffers into the enlarged tiled orders. -/
def enlargeEmb (d : TiledOrders J₀ σ) : Embedding d d.enlarge where
  onBuffer i := (OrderIso.refl (d.buffer i)).toOrderEmbedding
  onTile i := OrderEmbedding.ofMapLEIff (d.oldPt i) (fun _ _ => Sum.Lex.inl_le_inl_iff)


omit [LinearOrder J₀] in
/-- The enlarged tiles are again dense without endpoints of size `µ`. -/
theorem enlarge_isAt {μ : Cardinal.{u}} (d : TiledOrders J₀ σ) (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ) :
    d.enlarge.IsAt μ := by
  refine ⟨fun i => ?_, hd.2⟩
  obtain ⟨h1, h2, h3, h4⟩ := hd.1 i
  refine ⟨inferInstanceAs (DenselyOrdered (d.tile i ⊕ₗ d.tile i)),
    inferInstanceAs (NoMinOrder (d.tile i ⊕ₗ d.tile i)),
    inferInstanceAs (NoMaxOrder (d.tile i ⊕ₗ d.tile i)), ?_⟩
  change #(d.tile i ⊕ d.tile i) = μ
  rw [mk_sum, lift_id, h4, add_eq_self hμ]

variable {d d' : TiledOrders J₀ σ}

/-- A position mapped onto the tile of `t` lands in any set containing the image of the old
`t`-tile. -/
theorem Embedding.posMap_mem_cut (e : Embedding d d') (t : SlotLabel σ) {U : Set (d'.tile t)}
    (hU : ∀ x, e.onTile t x ∈ U) (p : d.Pos) (x : d'.tile t) (hx : e.posMap p = Pos.til t x) :
    x ∈ U := by
  rcases Pos.cases' p with ⟨j, rfl⟩ | ⟨i, b, rfl⟩ | ⟨i, y, rfl⟩
  · rw [Embedding.posMap_init] at hx
    exact absurd hx (Pos.init_ne_til _ _ _)
  · rw [Embedding.posMap_buf] at hx
    exact absurd hx (Pos.buf_ne_til _ _ _ _)
  · rw [Embedding.posMap_til] at hx
    obtain ⟨rfl, rfl⟩ := Pos.til_inj hx
    exact hU y

/-- The vertex map of `e` at `t`, into a cut of `I'_t` keeping the image of the old `t`-tile. -/
def Embedding.cutFactor (e : Embedding d d') (t : SlotLabel σ) (U : Set (d'.tile t))
    (hU : ∀ x, e.onTile t x ∈ U) : d.Vertex t.val ↪o d'.cut t U :=
  OrderEmbedding.ofStrictMono (fun p => ⟨e.vertexMap t.val p, e.posMap_mem_cut t hU p.val⟩)
    (fun _ _ h => (e.vertexMap t.val).strictMono h)

theorem Embedding.cutFactor_cutVertex (e : Embedding d d') (t : SlotLabel σ)
    (U : Set (d'.tile t)) (hU : ∀ x, e.onTile t x ∈ U) :
    (e.cutFactor t U hU).trans (d'.cutVertex t U) = e.vertexMap t.val := by
  ext
  rfl

theorem Embedding.initIncl_cutFactor (e : Embedding d d') (t : SlotLabel σ)
    (U : Set (d'.tile t)) (hU : ∀ x, e.onTile t x ∈ U) :
    (d.initIncl t.val).trans (e.cutFactor t U hU) = d'.cutInit t U := by
  ext
  rfl

end TiledOrders

namespace TiledPresentation

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {T : PointedOrderTemplate D} {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ} {d d' : TiledOrders T.J₀ σ} {X Y : GeometricSystem K n L}
  {PX : X.IsPointed D} {PY : Y.IsPointed D}

/-- A cut of `I'_t` keeping the image of the old `t`-tile contains the image of `P(X_t)`
(aec.tex 4420 "This base contains X_t"). -/
theorem tiledMap_mem_cutPoints (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') (t : SlotLabel σ) (U : Set (d'.tile t))
    (hU : ∀ x, e.onTile t x ∈ U) {x : (X.vertex t.val).carrier} (hx : x ∈ X.inP t.val) :
    tiledMap pX pY e t.val x ∈ pY.cutPoints t U := by
  let φ := (T.E.map (e.cutFactor t U hU)).comp (pX.iso t.val).toEmbedding
  have hφ : K.Strong φ :=
    K.strong_trans _ _ (strong_of_equiv K (pX.iso t.val) (X.inK t.val)) (T.E.map_strong _)
  have sq (y) : pY.cutMap t U (φ y) = tiledMap pX pY e t.val y := by
    apply (pY.iso t.val).injective
    change pY.iso t.val ((pY.iso t.val).symm _) = _
    rw [Language.Equiv.apply_symm_apply, iso_tiledMap, ← e.cutFactor_cutVertex t U hU]
    exact (DFunLike.congr_fun (T.E.map_comp (e.cutFactor t U hU) (d'.cutVertex t U))
      (pX.iso t.val y)).symm
  have cp : φ.comp (PX.copy t.val) = (cutModel (T := T) t U).copy := by
    ext a
    change T.E.map (e.cutFactor t U hU) (pX.iso t.val (PX.copy t.val a)) =
      T.E.map (d'.cutInit t U) (T.copy a)
    rw [pX.pointed, ← e.initIncl_cutFactor t U hU]
    exact (DFunLike.congr_fun (T.E.map_comp (d.initIncl t.val) (e.cutFactor t U hU))
      (T.copy a)).symm
  rw [PX.inP_eq] at hx
  exact ⟨φ x, inPointSet_map D φ hφ cp hx, sq x⟩

end TiledPresentation

section

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
  {L : Set (Finset (Fin n))}

/-- A pointed system re-pieced by a witnessing partition is pointed with the same copies
(Lemma 11.4). -/
def GeometricSystem.IsPointed.repiece {Z : GeometricSystem K n L} (PZ : Z.IsPointed D)
    (P : ∀ s, s ∈ L → Set (Z.vertex s).carrier) (hP : Z.IsWitnessingPartition P) :
    (Z.repiece P).IsPointed D where
  copy := PZ.copy
  copy_strong := PZ.copy_strong
  copy_delta := PZ.copy_delta
  root_diagram := PZ.root_diagram
  copy_comm := PZ.copy_comm
  inP_eq t := by
    change PointClosureOf (Z.indep t) _ = _
    rw [← hP.2.2 t, PZ.inP_eq]
    rfl
  indep_eq := PZ.indep_eq
  piece_disjoint := hP.1
  piece_indep F hF hsub := (PZ.indep_eq _ F).mp (hP.2.1 F hF hsub)

/-- A componentwise embedding of pointed systems carrying the pieces into the pieces is a
piece-carrying arrow: independence is the point independence of the vertices, preserved and
reflected by strong pointed maps (Theorem 10.5). -/
def PointedSystemEmb.toGeometricArrow (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) {X Y : GeometricSystem K n L} {PX : X.IsPointed D}
    {PY : Y.IsPointed D} (f : PointedSystemEmb PX PY) (hX : X.LargeVertices D)
    (hpiece : ∀ s hs, f.onVertex s '' X.piece s hs ⊆ Y.piece s hs) : GeometricArrow K X Y where
  onVertex := f.onVertex
  onVertex_strong := f.onVertex_strong
  comm := f.comm
  extends_piece := hpiece
  indep_image t S := by
    rw [PX.indep_eq, PY.indep_eq]
    exact pointIndep_map_iff K D hD _ _ (PX.copy t) (PY.copy t) (f.onVertex t) (X.inK t)
      (Y.inK t) (PX.copy_strong t) (f.onVertex_strong t) (f.pointed t) (hX t) hls0 S

end

end AEC
