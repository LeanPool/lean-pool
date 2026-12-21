/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledMove
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledPresentation
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114

/-!
# The system embedding induced by an embedding of tiled orders (Proposition 11.6(2))

aec.tex 4418: "Next consider componentwise order embeddings into enlarged tiles and buffers,
identifying the source with its image." `tiledMap` is `E(I_s ↪ I'_s)` read through the two
presentations; `tiledEmb` is the resulting componentwise strong system embedding of pointed
systems.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}

variable {T : PointedOrderTemplate D} {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ} {d d' : TiledOrders T.J₀ σ}
  {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}

/-- The vertex map induced by an embedding of tiled orders. -/
noncomputable def tiledMap (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') (s : Finset (Fin n)) :
    Language.Embedding K.τ (X.vertex s).carrier (Y.vertex s).carrier :=
  (pY.iso s).symm.toEmbedding.comp ((T.E.map (e.vertexMap s)).comp (pX.iso s).toEmbedding)

theorem iso_tiledMap (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') (s : Finset (Fin n)) (x : (X.vertex s).carrier) :
    pY.iso s (tiledMap pX pY e s x) = T.E.map (e.vertexMap s) (pX.iso s x) := by
  simp [tiledMap]

/-- The system embedding induced by an embedding of tiled orders: `E(I_s ↪ I'_s)` read through
the two presentations (aec.tex 4418 "identifying the source with its image"). -/
noncomputable def tiledEmb (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
    (e : TiledOrders.Embedding d d') : PointedSystemEmb PX PY where
  onVertex := tiledMap pX pY e
  onVertex_strong s :=
    have h1 := strong_of_equiv K (pX.iso s) (X.inK s)
    have h2 := K.strong_trans _ _ h1 (T.E.map_strong (e.vertexMap s))
    K.strong_trans _ _ h2 (strong_of_equiv K (pY.iso s).symm (K.strong_mem_cod _ h2))
  comm := by
    intro s t h
    ext x
    apply (pY.iso t).injective
    change pY.iso t (tiledMap pX pY e t (X.le h x)) =
      pY.iso t (Y.le h (tiledMap pX pY e s x))
    rw [iso_tiledMap, pY.comm h, iso_tiledMap, pX.comm h]
    have := congrArg (fun g => T.E.map g (pX.iso s x)) (e.vertexMap_incl h)
    simpa [T.E.map_comp] using this
  pointed := by
    intro s
    ext a
    apply (pY.iso s).injective
    change pY.iso s (tiledMap pX pY e s (PX.copy s a)) = pY.iso s (PY.copy s a)
    rw [iso_tiledMap, pX.pointed, pY.pointed]
    have := congrArg (fun g => T.E.map g (T.copy a)) (e.vertexMap_initIncl s)
    simpa [T.E.map_comp] using this

end
end AEC
