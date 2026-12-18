/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledInduced
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114Support

/-!
# Moving finite witnesses of a tiled presentation (Proposition 11.6(2))

aec.tex 4418: "Fix the finitely many old positions supporting a. Move every other position needed
for the witness into its corresponding old tile or buffer [...] Each witness remains in its
designated proper lower vertex, now in X, and its finite dependence diagram is preserved."

For a tiled order `dz` with a pointed copy of `M₀` on its initial order, an order embedding
`g : I^z_t ↪o I'_t` that fixes the initial order induces a strong embedding of `E(I^z_t)` into the
vertex `Y_t` over `M₀`, hence the point matroid of `E(I^z_t)` is the comap of the point matroid of
`Y_t` (Theorem 10.5, `pointMatroid_comap`). Two such embeddings therefore induce the same
independence on `E(I^z_t)`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {T : PointedOrderTemplate D} {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ} {d d' : TiledOrders T.J₀ σ}
  {Y : GeometricSystem K n L} {PY : Y.IsPointed D}

/-- The embedding `E(I^z_t) → Y_t` induced by an order embedding `I^z_t ↪o I'_t`. -/
noncomputable def vtxEmb (pY : TiledPresentation T d' PY) {dz : TiledOrders T.J₀ σ}
    (t : Finset (Fin n)) (g : dz.Vertex t ↪o d'.Vertex t) :
    Language.Embedding K.τ (T.E.obj (dz.Vertex t)).carrier (Y.vertex t).carrier :=
  (pY.iso t).symm.toEmbedding.comp (T.E.map g)

theorem vtxEmb_strong (pY : TiledPresentation T d' PY) {dz : TiledOrders T.J₀ σ}
    (t : Finset (Fin n)) (g : dz.Vertex t ↪o d'.Vertex t) : K.Strong (vtxEmb pY t g) := by
  have h1 := T.E.map_strong g
  have h0 := strong_of_equiv K (pY.iso t) (Y.inK t)
  have h2 : K.Mem (T.E.obj (d'.Vertex t)) := K.strong_mem_cod _ h0
  exact K.strong_trans _ _ h1 (strong_of_equiv K (pY.iso t).symm h2)

theorem iso_vtxEmb (pY : TiledPresentation T d' PY) {dz : TiledOrders T.J₀ σ}
    (t : Finset (Fin n)) (g : dz.Vertex t ↪o d'.Vertex t) (w : (T.E.obj (dz.Vertex t)).carrier) :
    pY.iso t (vtxEmb pY t g w) = T.E.map g w := by
  simp [vtxEmb]

/-- The pointed copy of `M₀` in `E(I^z_t)`, through the initial order. -/
noncomputable def zCopy (dz : TiledOrders T.J₀ σ) (t : Finset (Fin n)) :
    Language.Embedding K.τ D.M0.carrier (T.E.obj (dz.Vertex t)).carrier :=
  (T.E.map (dz.initIncl t)).comp T.copy

theorem zCopy_strong (_pY : TiledPresentation T d' PY) {dz : TiledOrders T.J₀ σ}
    (t : Finset (Fin n)) : K.Strong (zCopy (K := K) dz t) :=
  K.strong_trans _ _ T.copy_strong (T.E.map_strong _)

theorem vtxEmb_zCopy (pY : TiledPresentation T d' PY) {dz : TiledOrders T.J₀ σ}
    (t : Finset (Fin n)) (g : dz.Vertex t ↪o d'.Vertex t)
    (hg : (dz.initIncl t).trans g = d'.initIncl t) :
    (vtxEmb pY t g).comp (zCopy dz t) = PY.copy t := by
  ext a
  apply (pY.iso t).injective
  change pY.iso t (vtxEmb pY t g (T.E.map (dz.initIncl t) (T.copy a))) = pY.iso t (PY.copy t a)
  rw [iso_vtxEmb, pY.pointed, ← hg]
  have := congrArg (fun h => T.E.map h (T.copy a)) hg
  simp [T.E.map_comp]

theorem zModel_mem (pY : TiledPresentation T d' PY) {dz : TiledOrders T.J₀ σ}
    (t : Finset (Fin n)) (g : dz.Vertex t ↪o d'.Vertex t) :
    K.Mem (T.E.obj (dz.Vertex t)) :=
  K.strong_mem_dom _ (vtxEmb_strong pY t g)

theorem zModel_card (dz : TiledOrders T.J₀ σ) (t : Finset (Fin n)) :
    D.lam0 ≤ Model.card (T.E.obj (dz.Vertex t)) := by
  have := Cardinal.mk_le_of_injective (zCopy (K := K) dz t).injective
  rw [← D.card_eq]
  exact this

/-- The point matroid of `E(I^z_t)`, with the copy of `M₀` through the initial order. -/
noncomputable def zMat [CategoricalUnbounded K] (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (pY : TiledPresentation T d' PY) {dz : TiledOrders T.J₀ σ} (t : Finset (Fin n))
    (g : dz.Vertex t ↪o d'.Vertex t) : Matroid (T.E.obj (dz.Vertex t)).carrier :=
  pointMatroid K D hD (T.E.obj (dz.Vertex t)) (zCopy dz t) (zModel_mem pY t g)
    (zCopy_strong pY t) (zModel_card dz t) hls0

/-- Along an order embedding fixing the initial order, the point matroid of `E(I^z_t)` is the
comap of the point matroid of `Y_t`. -/
theorem zMat_comap [CategoricalUnbounded K] (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (pY : TiledPresentation T d' PY) (hY : Y.LargeVertices D) {dz : TiledOrders T.J₀ σ}
    (t : Finset (Fin n)) (g g' : dz.Vertex t ↪o d'.Vertex t)
    (_hg : (dz.initIncl t).trans g = d'.initIncl t) (hg' : (dz.initIncl t).trans g' =
      d'.initIncl t) :
    zMat hD hls0 pY t g = (PY.mat hD hls0 hY t).comap (vtxEmb pY t g') := by
  have h := pointMatroid_comap K D hD hls0 (T.E.obj (dz.Vertex t)) (Y.vertex t) (zCopy dz t)
    (PY.copy t) (vtxEmb pY t g') (zModel_mem pY t g) (Y.inK t) (zCopy_strong pY t)
    (PY.copy_strong t) (vtxEmb_strong pY t g') (vtxEmb_zCopy pY t g' hg')
    (zModel_card dz t) (hY t)
  exact h

/-- Push a support term forward along an order embedding. -/
def SupportTerm.mapTerm {lab : Type u} {arity : lab → ℕ} {I J : Type u} [LinearOrder I]
    [LinearOrder J] (g : I ↪o J) (τ : SupportTerm lab arity I) : SupportTerm lab arity J :=
  ⟨τ.label, g ∘ τ.pos, g.strictMono.comp τ.increasing⟩

/-- Lift a support term whose positions all lie in the range of an order embedding. -/
noncomputable def SupportTerm.liftTerm {lab : Type u} {arity : lab → ℕ} {I J : Type u}
    [LinearOrder I] [LinearOrder J] (g : I ↪o J) (τ : SupportTerm lab arity J)
    (h : ∀ k, τ.pos k ∈ Set.range g) : SupportTerm lab arity I where
  label := τ.label
  pos := fun k => Classical.choose (h k)
  increasing := fun a b hab => g.lt_iff_lt.mp (by
    rw [Classical.choose_spec (h a), Classical.choose_spec (h b)]
    exact τ.increasing hab)

theorem SupportTerm.liftTerm_pos {lab : Type u} {arity : lab → ℕ} {I J : Type u}
    [LinearOrder I] [LinearOrder J] (g : I ↪o J) (τ : SupportTerm lab arity J)
    (h : ∀ k, τ.pos k ∈ Set.range g) (k : Fin (arity τ.label)) :
    g ((SupportTerm.liftTerm g τ h).pos k) = τ.pos k :=
  Classical.choose_spec (h k)

theorem SupportTerm.mapTerm_liftTerm {lab : Type u} {arity : lab → ℕ} {I J : Type u}
    [LinearOrder I] [LinearOrder J] (g : I ↪o J) (τ : SupportTerm lab arity J)
    (h : ∀ k, τ.pos k ∈ Set.range g) :
    SupportTerm.mapTerm g (SupportTerm.liftTerm g τ h) = τ :=
  SupportTerm.ext_of_label_eq rfl (fun a => by
    have := SupportTerm.liftTerm_pos g τ h a
    exact this)

theorem OrderPresentation.realize_mapTerm (E : OrderPresentation K) {I J : Type u}
    [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] (g : I ↪o J)
    (τ : SupportTerm E.lab E.arity I) :
    E.map g (E.realize τ) = E.realize (SupportTerm.mapTerm g τ) :=
  E.realize_map g τ

variable {X : GeometricSystem K n L} {PX : X.IsPointed D}

/-- **Moving a finite witness into the old tiles** (aec.tex 4418). For finite `G ⊆ X_t` and
finite `Λ ⊆ Y_t` of points coming from proper lower vertices of `Y`, there are two strong
embeddings `ε, ε'` of a model `M = E(I^z_t)` into `Y_t` over `M₀` inducing the same independence
on subsets of `M`, which agree with `f` on `G`, and send `Λ` to points `f(x'')` with `x''` a point
coming from a proper lower vertex of `X`. -/
theorem tiled_move [CategoricalUnbounded K] (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ)
    (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') (hX : X.LargeVertices D) (hY : Y.LargeVertices D)
    (t : Finset (Fin n)) (G : Finset (X.vertex t).carrier) (Λ : Finset (Y.vertex t).carrier)
    (hΛ : ∀ y ∈ Λ, ∃ r, ∃ hr : r ⊂ t, ∃ z, z ∈ Y.inP r ∧ Y.le (le_of_lt hr) z = y) :
    ∃ (M : Model K.τ) (ε ε' : Language.Embedding K.τ M.carrier (Y.vertex t).carrier),
      (∀ S : Set M.carrier, (PY.mat hD hls0 hY t).Indep (ε '' S) ↔
        (PY.mat hD hls0 hY t).Indep (ε' '' S)) ∧
      (∀ x ∈ G, ∃ w, ε w = tiledMap pX pY e t x ∧ ε' w = tiledMap pX pY e t x) ∧
      (∀ y ∈ Λ, ∃ w, ε w = y ∧ ∃ r, ∃ hr : r ⊂ t, ∃ x' : (X.vertex r).carrier,
        x' ∈ X.inP r ∧ ε' w = tiledMap pX pY e t (X.le (le_of_lt hr) x')) := by
  classical
  choose τx hτx using fun x : ↥G => T.E.realize_surjective (pX.iso t x.1)
  choose r hr z hz hzy using fun y : ↥Λ => hΛ y.1 y.2
  choose τy hτy using fun y : ↥Λ => T.E.realize_surjective (pY.iso (r y) (z y))
  let P₀ : Finset d'.Pos :=
    (Finset.univ.biUnion fun x : ↥G => Finset.univ.image fun k =>
        (e.vertexMap t ((τx x).pos k)).1) ∪
    (Finset.univ.biUnion fun y : ↥Λ => Finset.univ.image fun k => ((τy y).pos k).1)
  obtain ⟨dz, eι, eφ, hits, hfix⟩ := TiledOrders.exists_zdata hd hμ e P₀
  let g1 : dz.Vertex t ↪o d'.Vertex t := eι.vertexMap t
  let g2 : dz.Vertex t ↪o d'.Vertex t := (eφ.vertexMap t).trans (e.vertexMap t)
  have hg1 : (dz.initIncl t).trans g1 = d'.initIncl t := eι.vertexMap_initIncl t
  have hg2 : (dz.initIncl t).trans g2 = d'.initIncl t := by
    ext j
    have h1 : eφ.vertexMap t (dz.initIncl t j) = d.initIncl t j :=
      DFunLike.congr_fun (eφ.vertexMap_initIncl t) j
    have h2 : e.vertexMap t (d.initIncl t j) = d'.initIncl t j :=
      DFunLike.congr_fun (e.vertexMap_initIncl t) j
    change e.vertexMap t (eφ.vertexMap t (dz.initIncl t j)) = d'.initIncl t j
    rw [h1, h2]
  have memx : ∀ (x : ↥G) k, (e.vertexMap t ((τx x).pos k)).1 ∈ P₀ := fun x k =>
    Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
      ⟨x, Finset.mem_univ _, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩))
  have memy : ∀ (y : ↥Λ) k, ((τy y).pos k).1 ∈ P₀ := fun y k =>
    Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨y, Finset.mem_univ _, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩))
  have key_x : ∀ x : ↥G, ∃ τ' : SupportTerm T.E.lab T.E.arity (dz.Vertex t),
      SupportTerm.mapTerm g1 τ' = SupportTerm.mapTerm (e.vertexMap t) (τx x) ∧
      SupportTerm.mapTerm (eφ.vertexMap t) τ' = τx x := by
    intro x
    have hmem : ∀ k, (SupportTerm.mapTerm (e.vertexMap t) (τx x)).pos k ∈ Set.range g1 := by
      intro k
      obtain ⟨q', hq'⟩ := hits t (e.vertexMap t ((τx x).pos k)) (memx x k)
      exact ⟨q', hq'⟩
    refine ⟨SupportTerm.liftTerm g1 _ hmem, SupportTerm.mapTerm_liftTerm g1 _ hmem, ?_⟩
    refine SupportTerm.ext_of_label_eq rfl (fun a => ?_)
    exact hfix t _ _ (SupportTerm.liftTerm_pos g1 _ hmem a)
  have key_y : ∀ y : ↥Λ, ∃ τ' : SupportTerm T.E.lab T.E.arity (dz.Vertex (r y)),
      SupportTerm.mapTerm (eι.vertexMap (r y)) τ' = τy y := by
    intro y
    have hmem : ∀ k, (τy y).pos k ∈ Set.range (eι.vertexMap (r y)) := by
      intro k
      obtain ⟨q', hq'⟩ := hits (r y) ((τy y).pos k) (memy y k)
      exact ⟨q', hq'⟩
    exact ⟨SupportTerm.liftTerm _ _ hmem, SupportTerm.mapTerm_liftTerm _ _ hmem⟩
  have hmatE := zMat_comap hD hls0 pY hY t g1 g1 hg1 hg1
  have hmatE' := zMat_comap hD hls0 pY hY t g1 g2 hg1 hg2
  refine ⟨T.E.obj (dz.Vertex t), vtxEmb pY t g1, vtxEmb pY t g2, ?_, ?_, ?_⟩
  · intro S
    rw [← Matroid.indep_comap_image (vtxEmb pY t g1).injective,
      ← Matroid.indep_comap_image (vtxEmb pY t g2).injective, ← hmatE, ← hmatE']
  · intro x hx
    obtain ⟨τ', h1, h2⟩ := key_x ⟨x, hx⟩
    have hE : T.E.map (e.vertexMap t) (T.E.realize (τx ⟨x, hx⟩)) =
        T.E.realize (SupportTerm.mapTerm (e.vertexMap t) (τx ⟨x, hx⟩)) :=
      OrderPresentation.realize_mapTerm T.E _ _
    refine ⟨T.E.realize τ', ?_, ?_⟩
    · apply (pY.iso t).injective
      rw [iso_vtxEmb, iso_tiledMap, ← hτx ⟨x, hx⟩]
      rw [OrderPresentation.realize_mapTerm, h1, ← hE]
    · apply (pY.iso t).injective
      rw [iso_vtxEmb, iso_tiledMap, ← hτx ⟨x, hx⟩]
      change T.E.map ((eφ.vertexMap t).trans (e.vertexMap t)) (T.E.realize τ') = _
      rw [T.E.map_comp]
      change T.E.map (e.vertexMap t) (T.E.map (eφ.vertexMap t) (T.E.realize τ')) = _
      rw [OrderPresentation.realize_mapTerm, h2]
  · intro y hy
    let yy : ↥Λ := ⟨y, hy⟩
    obtain ⟨τ', h1⟩ := key_y yy
    have hsub : r yy ⊆ t := (hr yy).subset
    let ρ := T.E.realize τ'
    have hσ : T.E.map (eφ.vertexMap (r yy)) ρ =
        T.E.realize (SupportTerm.mapTerm (eφ.vertexMap (r yy)) τ') :=
      OrderPresentation.realize_mapTerm T.E _ _
    set x' : (X.vertex (r yy)).carrier :=
      (pX.iso (r yy)).symm (T.E.realize (SupportTerm.mapTerm (eφ.vertexMap (r yy)) τ')) with hx'
    have hA : vtxEmb pY t g1 (T.E.map (dz.incl hsub) ρ) = y := by
      apply (pY.iso t).injective
      rw [iso_vtxEmb]
      have hc : (dz.incl hsub).trans g1 = (eι.vertexMap (r yy)).trans (d'.incl hsub) :=
        eι.vertexMap_incl hsub
      calc T.E.map g1 (T.E.map (dz.incl hsub) ρ)
          = T.E.map ((dz.incl hsub).trans g1) ρ := by rw [T.E.map_comp]; rfl
        _ = T.E.map ((eι.vertexMap (r yy)).trans (d'.incl hsub)) ρ := by rw [hc]
        _ = T.E.map (d'.incl hsub) (T.E.map (eι.vertexMap (r yy)) ρ) := by
          rw [T.E.map_comp]; rfl
        _ = T.E.map (d'.incl hsub) (pY.iso (r yy) (z yy)) := by
          rw [OrderPresentation.realize_mapTerm, h1, hτy yy]
        _ = pY.iso t (Y.le hsub (z yy)) := (pY.comm hsub (z yy)).symm
        _ = pY.iso t y := by rw [hzy yy]
    have hC : vtxEmb pY t g2 (T.E.map (dz.incl hsub) ρ) = tiledMap pX pY e t (X.le hsub
        ((pX.iso (r yy)).symm (T.E.realize (SupportTerm.mapTerm (eφ.vertexMap (r yy)) τ')))) := by
      apply (pY.iso t).injective
      rw [iso_vtxEmb, iso_tiledMap, pX.comm hsub, (pX.iso (r yy)).apply_symm_apply]
      have hc2 : (dz.incl hsub).trans g2 =
          ((eφ.vertexMap (r yy)).trans (e.vertexMap (r yy))).trans (d'.incl hsub) := by
        ext p; rfl
      have hc3 := e.vertexMap_incl hsub
      calc T.E.map g2 (T.E.map (dz.incl hsub) ρ)
          = T.E.map ((dz.incl hsub).trans g2) ρ := by rw [T.E.map_comp (dz.incl hsub) g2]; rfl
        _ = T.E.map (((eφ.vertexMap (r yy)).trans (e.vertexMap (r yy))).trans (d'.incl hsub)) ρ
          := by
          rw [hc2]
        _ = T.E.map (d'.incl hsub) (T.E.map (e.vertexMap (r yy))
              (T.E.map (eφ.vertexMap (r yy)) ρ)) := by
          rw [T.E.map_comp ((eφ.vertexMap (r yy)).trans (e.vertexMap (r yy))) (d'.incl hsub),
            T.E.map_comp (eφ.vertexMap (r yy)) (e.vertexMap (r yy))]; rfl
        _ = T.E.map (d'.incl hsub) (T.E.map (e.vertexMap (r yy))
              (T.E.realize (SupportTerm.mapTerm (eφ.vertexMap (r yy)) τ'))) := by rw [hσ]
        _ = T.E.map ((e.vertexMap (r yy)).trans (d'.incl hsub))
              (T.E.realize (SupportTerm.mapTerm (eφ.vertexMap (r yy)) τ')) := by
          rw [T.E.map_comp (e.vertexMap (r yy)) (d'.incl hsub)]; rfl
        _ = T.E.map ((d.incl hsub).trans (e.vertexMap t))
              (T.E.realize (SupportTerm.mapTerm (eφ.vertexMap (r yy)) τ')) := by rw [← hc3]
        _ = T.E.map (e.vertexMap t) (T.E.map (d.incl hsub)
              (T.E.realize (SupportTerm.mapTerm (eφ.vertexMap (r yy)) τ'))) := by
          rw [T.E.map_comp (d.incl hsub) (e.vertexMap t)]; rfl
    refine ⟨T.E.map (dz.incl hsub) ρ, hA, r yy, hr yy, x', ?_, hC⟩
    have hyE : y ∈ (PY.mat hD hls0 hY t).E := by
      have h1 : z yy ∈ (PY.mat hD hls0 hY (r yy)).E := by
        rw [PY.mat_E hD hls0 hY]; exact hz yy
      rw [PY.mat_le hD hls0 hY hsub, Matroid.comap_ground_eq] at h1
      have h5 : y = Y.le hsub (z yy) := (hzy yy).symm
      rw [h5]; exact h1
    have hε'E : vtxEmb pY t g2 (T.E.map (dz.incl hsub) ρ) ∈ (PY.mat hD hls0 hY t).E := by
      have h2 : T.E.map (dz.incl hsub) ρ ∈ (zMat hD hls0 pY t g1).E := by
        rw [hmatE, Matroid.comap_ground_eq]
        change vtxEmb pY t g1 (T.E.map (dz.incl hsub) ρ) ∈ (PY.mat hD hls0 hY t).E
        rw [hA]; exact hyE
      rw [hmatE', Matroid.comap_ground_eq] at h2
      exact h2
    rw [hC] at hε'E
    have h3 : X.le hsub x' ∈ (PX.mat hD hls0 hX t).E := by
      rw [(tiledEmb pX pY e).mat_comap hD hls0 hX hY t, Matroid.comap_ground_eq]
      exact hε'E
    have h4 : x' ∈ (PX.mat hD hls0 hX (r yy)).E := by
      rw [PX.mat_le hD hls0 hX hsub, Matroid.comap_ground_eq]
      exact h3
    rwa [PX.mat_E hD hls0 hX] at h4

/-- The points of `X_t` coming from points of proper lower vertices. -/
def GeometricSystem.lowerPts (X : GeometricSystem K n L) (t : Finset (Fin n)) :
    Set (X.vertex t).carrier :=
  {y | ∃ r, ∃ hrt : r ⊂ t, ∃ z, z ∈ X.inP r ∧ X.le (le_of_lt hrt) z = y}

/-- **Transfer of independence over the lower points** (aec.tex 4418). For finite `G ⊆ X_t` and a
finite set `Λ` of lower points of `Y_t`, independence of `f(S) ∪ Λ` in `Y_t` (`S ⊆ G`) is
independence of `S ∪ Λ''` in `X_t`, for a finite set `Λ''` of lower points of `X_t`. -/
theorem tiled_transfer [CategoricalUnbounded K] (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ)
    (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') (hX : X.LargeVertices D) (hY : Y.LargeVertices D)
    (t : Finset (Fin n)) (G : Finset (X.vertex t).carrier) (Λ : Finset (Y.vertex t).carrier)
    (hΛ : ∀ y ∈ Λ, ∃ r, ∃ hr : r ⊂ t, ∃ z, z ∈ Y.inP r ∧ Y.le (le_of_lt hr) z = y) :
    ∃ Λ'' : Set (X.vertex t).carrier, Λ''.Finite ∧ Λ'' ⊆ X.lowerPts t ∧
      (∀ S : Set (X.vertex t).carrier, S ⊆ ↑G →
        ((PY.mat hD hls0 hY t).Indep (tiledMap pX pY e t '' S ∪ ↑Λ) ↔
          (PX.mat hD hls0 hX t).Indep (S ∪ Λ''))) ∧
      (∀ x ∈ G, tiledMap pX pY e t x ∈ Λ → x ∈ Λ'') := by
  classical
  obtain ⟨M, ε, ε', hiff, hG, hL⟩ := tiled_move hD hls0 hd hμ pX pY e hX hY t G Λ hΛ
  choose wG hwG hwG' using fun x : ↥G => hG x.1 x.2
  choose wL hwL r hr x' hx'P hx'eq using fun y : ↥Λ => hL y.1 y.2
  let f := tiledMap pX pY e t
  have hf : Function.Injective f := (tiledMap pX pY e t).injective
  let low : ↥Λ → (X.vertex t).carrier := fun y => X.le (le_of_lt (hr y)) (x' y)
  have hmat : PX.mat hD hls0 hX t = (PY.mat hD hls0 hY t).comap f :=
    (tiledEmb pX pY e).mat_comap hD hls0 hX hY t
  refine ⟨Set.range low, Set.finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨r y, hr y, x' y, hx'P y, rfl⟩
  · intro S hS
    let Sw : Set M.carrier := {w | ∃ x : ↥G, x.1 ∈ S ∧ w = wG x}
    let Lw : Set M.carrier := Set.range wL
    have h1 : ε '' (Sw ∪ Lw) = f '' S ∪ ↑Λ := by
      ext v
      simp only [Set.image_union, Set.mem_union, Set.mem_image, Sw, Lw, Set.mem_range,
        Set.mem_ofPred_eq, Finset.mem_coe]
      constructor
      · rintro (⟨w, ⟨x, hxS, rfl⟩, rfl⟩ | ⟨w, ⟨y, rfl⟩, rfl⟩)
        · exact Or.inl ⟨x.1, hxS, (hwG x).symm⟩
        · exact Or.inr (by rw [hwL y]; exact y.2)
      · rintro (⟨x, hxS, rfl⟩ | hv)
        · exact Or.inl ⟨wG ⟨x, hS hxS⟩, ⟨⟨x, hS hxS⟩, hxS, rfl⟩, hwG _⟩
        · exact Or.inr ⟨wL ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hwL _⟩
    have h2 : ε' '' (Sw ∪ Lw) = f '' (S ∪ Set.range low) := by
      rw [Set.image_union]
      ext v
      simp only [Set.image_union, Set.mem_union, Set.mem_image, Sw, Lw, Set.mem_range,
        Set.mem_ofPred_eq]
      constructor
      · rintro (⟨w, ⟨x, hxS, rfl⟩, rfl⟩ | ⟨w, ⟨y, rfl⟩, rfl⟩)
        · exact Or.inl ⟨x.1, hxS, (hwG' x).symm⟩
        · exact Or.inr ⟨low y, ⟨y, rfl⟩, (hx'eq y).symm⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, ⟨y, rfl⟩, rfl⟩)
        · exact Or.inl ⟨wG ⟨x, hS hx⟩, ⟨⟨x, hS hx⟩, hx, rfl⟩, hwG' _⟩
        · exact Or.inr ⟨wL y, ⟨y, rfl⟩, hx'eq y⟩
    rw [hmat, Matroid.indep_comap_image hf, ← h1, hiff, h2]
  · intro x hx hxΛ
    let y : ↥Λ := ⟨f x, hxΛ⟩
    have hw : wL y = wG ⟨x, hx⟩ := ε.injective ((hwL y).trans (hwG ⟨x, hx⟩).symm)
    have : f x = f (low y) := by
      have h3 := hx'eq y
      rw [hw, hwG'] at h3
      exact h3
    exact ⟨y, (hf this).symm⟩

theorem GeometricSystem.lowerPts_subset_inP [CategoricalUnbounded K] (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) (Z : GeometricSystem K n L) (PZ : Z.IsPointed D)
    (hZ : Z.LargeVertices D) (t : Finset (Fin n)) : Z.lowerPts t ⊆ Z.inP t := by
  rintro _ ⟨r, hr, z, hz, rfl⟩
  have h1 : z ∈ (PZ.mat hD hls0 hZ r).E := by rw [PZ.mat_E hD hls0 hZ]; exact hz
  rw [PZ.mat_le hD hls0 hZ (le_of_lt hr), Matroid.comap_ground_eq] at h1
  exact (PZ.mat_E hD hls0 hZ t) ▸ h1

theorem GeometricSystem.relativeSpan_eq_closure [CategoricalUnbounded K] (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) (Z : GeometricSystem K n L) (PZ : Z.IsPointed D)
    (hZ : Z.LargeVertices D) (t : Finset (Fin n)) :
    RelativeSpan K Z t = (PZ.mat hD hls0 hZ t).closure (Z.lowerPts t) :=
  PZ.pcl_eq hD hls0 hZ t (Z.lowerPts_subset_inP hD hls0 PZ hZ t)

/-- **Relative independence is preserved by an embedding of tiled orders** (aec.tex 4418). -/
theorem tiledEmb_preservesRelIndep [CategoricalUnbounded K] (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) {μ : Cardinal.{u}} (hd : d.IsAt μ) (hμ : ℵ₀ ≤ μ)
    (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') (hX : X.LargeVertices D) (hY : Y.LargeVertices D) :
    (tiledEmb pX pY e).PreservesRelIndep := by
  classical
  intro t F hFfin hF
  obtain ⟨hFP, hFdisj, hFind⟩ := hF
  let f := tiledMap pX pY e t
  have hf : Function.Injective f := (tiledMap pX pY e t).injective
  have hmat : PX.mat hD hls0 hX t = (PY.mat hD hls0 hY t).comap f :=
    (tiledEmb pX pY e).mat_comap hD hls0 hX hY t
  have hXE := PX.mat_E hD hls0 hX t
  have hYE := PY.mat_E hD hls0 hY t
  have hlowX : X.lowerPts t ⊆ RelativeSpan K X t := by
    rw [X.relativeSpan_eq_closure hD hls0 PX hX t]
    exact (PX.mat hD hls0 hX t).subset_closure _
      (by rw [hXE]; exact X.lowerPts_subset_inP hD hls0 PX hX t)
  obtain ⟨I, hI⟩ := (PY.mat hD hls0 hY t).exists_isBasis (Y.lowerPts t)
    (by rw [hYE]; exact Y.lowerPts_subset_inP hD hls0 PY hY t)
  -- finite parts of `f(F)` together with finite subsets of the basis `I` are independent
  have core : ∀ (G : Set (X.vertex t).carrier) (J : Set (Y.vertex t).carrier), G ⊆ F → J ⊆ I →
    G.Finite → J.Finite →
      (PY.mat hD hls0 hY t).Indep (f '' G ∪ J) ∧ ∀ x ∈ G, f x ∈ J → False := by
    intro G J hGF hJI hGfin hJfin
    have hJlow : ∀ y ∈ hJfin.toFinset, ∃ r, ∃ hr : r ⊂ t, ∃ z, z ∈ Y.inP r ∧
        Y.le (le_of_lt hr) z = y :=
      fun y hy => hI.subset (hJI (hJfin.mem_toFinset.mp hy))
    obtain ⟨Λ'', hΛfin, hΛlow, h1, h3⟩ :=
      tiled_transfer hD hls0 hd hμ pX pY e hX hY t hGfin.toFinset hJfin.toFinset hJlow
    have hΛrel : Λ'' ⊆ RelativeSpan K X t := hΛlow.trans hlowX
    have hind0 : (PX.mat hD hls0 hX t).Indep Λ'' := by
      have := (h1 ∅ (by simp)).mp (by simpa using hI.indep.subset hJI)
      simpa using this
    have hXindep : X.indep t Λ'' := (PX.indep_iff hD hls0 hX t Λ'').mpr ⟨hΛfin, hind0⟩
    have hGΛ : X.indep t (G ∪ Λ'') := hFind G hGF hGfin Λ'' hΛrel hΛfin hXindep
    have hGΛ' : (PX.mat hD hls0 hX t).Indep (G ∪ Λ'') := ((PX.indep_iff hD hls0 hX t _).mp hGΛ).2
    refine ⟨?_, ?_⟩
    · have := (h1 G (by simp)).mpr hGΛ'
      simpa using this
    · intro x hx hxJ
      have hxΛ := h3 x (by simpa using hx) (by simpa using hxJ)
      exact Set.disjoint_left.mp hFdisj (hGF hx) (hΛrel hxΛ)
  rw [PY.indepOver_iff hD hls0 hY t, Y.relativeSpan_eq_closure hD hls0 PY hY t,
    hI.isBasis_closure_right.contract_indep_iff]
  refine ⟨?_, ?_⟩
  · apply Matroid.indep_of_forall_finite_subset_indep
    intro S hS hSfin
    have hGfin : (f ⁻¹' S ∩ F).Finite := (hSfin.preimage hf.injOn).subset Set.inter_subset_left
    have := (core (f ⁻¹' S ∩ F) (S ∩ I) Set.inter_subset_right Set.inter_subset_right hGfin
      (hSfin.subset Set.inter_subset_left)).1
    refine this.subset ?_
    intro v hv
    rcases hS hv with ⟨x, hx, rfl⟩ | hvI
    · exact Or.inl ⟨x, ⟨hv, hx⟩, rfl⟩
    · exact Or.inr ⟨hv, hvI⟩
  · rw [Set.disjoint_left]
    rintro v hvcl ⟨x, hx, rfl⟩
    have hcl : f x ∈ (PY.mat hD hls0 hY t).closure I := by
      rw [hI.closure_eq_closure]; exact hvcl
    obtain ⟨J, hJI, hJfin, hJind, hxJ⟩ := Matroid.exists_mem_finite_closure_of_mem_closure hcl
    have hcore := core {x} J (Set.singleton_subset_iff.mpr hx) hJI (Set.finite_singleton x) hJfin
    rcases hJind.mem_closure_iff.mp hxJ with hdep | hmem
    · exact hdep.not_indep (by simpa using hcore.1)
    · exact hcore.2 x rfl hmem

end
end AEC
