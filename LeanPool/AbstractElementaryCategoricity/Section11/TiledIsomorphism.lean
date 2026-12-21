/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Proposition116Clauses

/-!
# Joint isomorphisms of tiled presentations

The slot maps are shared by all vertices. Proposition 11.6 supplies arrows in both
directions; functoriality, rather than vertexwise orbit comparisons, proves that
they are inverse and simultaneously carry any chosen family of support terms.
-/

@[expose] public section

namespace AEC

universe u

namespace TiledOrders.Embedding

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ}
  {L : Set (Finset (Fin n))} {σ : ActiveLabel L ↪ ℕ}
  {d d' : TiledOrders J₀ σ}

/-- Regard a family of tile and buffer isomorphisms as an embedding of tiled orders. -/
def ofSlotIso (b : ∀ i, d.buffer i ≃o d'.buffer i)
    (t : ∀ i, d.tile i ≃o d'.tile i) : TiledOrders.Embedding d d' :=
  ⟨fun i => (b i).toOrderEmbedding, fun i => (t i).toOrderEmbedding⟩

theorem ofSlotIso_inverse (b : ∀ i, d.buffer i ≃o d'.buffer i)
    (t : ∀ i, d.tile i ≃o d'.tile i) (s : Finset (Fin n)) (x : d.Vertex s) :
    (ofSlotIso (fun i => (b i).symm) (fun i => (t i).symm)).vertexMap s
      ((ofSlotIso b t).vertexMap s x) = x := by
  apply Subtype.ext
  rcases x with ⟨p, hp⟩
  rcases p with j | ⟨i, q⟩
  · rfl
  · rcases q with q | q
    · change TiledOrders.Pos.buf i ((b i).symm (b i q)) = TiledOrders.Pos.buf i q
      rw [OrderIso.symm_apply_apply]
    · change TiledOrders.Pos.til i ((t i).symm (t i q)) = TiledOrders.Pos.til i q
      rw [OrderIso.symm_apply_apply]

theorem ofSlotIso_trans_inverse (b : ∀ i, d.buffer i ≃o d'.buffer i)
    (t : ∀ i, d.tile i ≃o d'.tile i) (s : Finset (Fin n)) :
    ((ofSlotIso b t).vertexMap s).trans
      ((ofSlotIso (fun i => (b i).symm) (fun i => (t i).symm)).vertexMap s) =
        (OrderIso.refl (d.Vertex s)).toOrderEmbedding := by
  ext x
  exact ofSlotIso_inverse b t s x

end TiledOrders.Embedding

namespace TiledPresentation

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {T : PointedOrderTemplate D} {n : ℕ} {L : Set (Finset (Fin n))}
  {σ : ActiveLabel L ↪ ℕ} {d d' : TiledOrders T.J₀ σ}
  {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}

/-- Inverse slot maps induce inverse actual arrows, including the partition-extension
condition, not just a family of vertex isomorphisms. -/
theorem exists_inverse_arrows (pX : TiledPresentation T d PX)
    (pY : TiledPresentation T d' PY) {μ ν : Cardinal.{u}}
    (hXY : Prop116Arrows T n L μ ν) (hYX : Prop116Arrows T n L ν μ)
    (hd : d.IsAt μ) (hd' : d'.IsAt ν)
    (b : ∀ i, d.buffer i ≃o d'.buffer i)
    (t : ∀ i, d.tile i ≃o d'.tile i) :
    ∃ (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PX),
      (∀ s x, g.onVertex s (f.onVertex s x) = x) ∧
      (∀ s y, f.onVertex s (g.onVertex s y) = y) ∧
      (∀ s x, pY.iso s (f.onVertex s x) =
        T.E.map ((TiledOrders.Embedding.ofSlotIso b t).vertexMap s) (pX.iso s x)) := by
  let e := TiledOrders.Embedding.ofSlotIso b t
  let e' := TiledOrders.Embedding.ofSlotIso (fun i => (b i).symm) (fun i => (t i).symm)
  obtain ⟨f, hf⟩ := hXY σ d d' hd hd' X Y PX PY pX pY e
  obtain ⟨g, hg⟩ := hYX σ d' d hd' hd Y X PY PX pY pX e'
  refine ⟨f, g, ?_, ?_, hf⟩
  · intro s x
    apply (pX.iso s).injective
    rw [hg, hf]
    change ((T.E.map (e'.vertexMap s)).comp (T.E.map (e.vertexMap s))) _ = _
    rw [← T.E.map_comp, TiledOrders.Embedding.ofSlotIso_trans_inverse, T.E.map_id]
    rfl
  · intro s y
    apply (pY.iso s).injective
    rw [hf, hg]
    change ((T.E.map (e.vertexMap s)).comp (T.E.map (e'.vertexMap s))) _ = _
    have he : (e'.vertexMap s).trans (e.vertexMap s) =
        (OrderIso.refl (d'.Vertex s)).toOrderEmbedding :=
      TiledOrders.Embedding.ofSlotIso_trans_inverse
        (fun i => (b i).symm) (fun i => (t i).symm) s
    rw [← T.E.map_comp, he, T.E.map_id]
    rfl

/-- A single pair of system arrows matches all chosen terms, even when their supports
occur in different vertices. The same slot maps must be used for every occurrence. -/
theorem exists_inverse_arrows_matching (pX : TiledPresentation T d PX)
    (pY : TiledPresentation T d' PY) {μ ν : Cardinal.{u}}
    (hXY : Prop116Arrows T n L μ ν) (hYX : Prop116Arrows T n L ν μ)
    (hd : d.IsAt μ) (hd' : d'.IsAt ν)
    (b : ∀ i, d.buffer i ≃o d'.buffer i)
    (t : ∀ i, d.tile i ≃o d'.tile i)
    {ι : Type u} (v : ι → Finset (Fin n)) (lab : ι → T.E.lab)
    (xs : ∀ i, Fin (T.E.arity (lab i)) → d.Vertex (v i))
    (ys : ∀ i, Fin (T.E.arity (lab i)) → d'.Vertex (v i))
    (hx : ∀ i, StrictMono (xs i)) (hy : ∀ i, StrictMono (ys i))
    (hmatch : ∀ i k,
      (TiledOrders.Embedding.ofSlotIso b t).vertexMap (v i) (xs i k) = ys i k) :
    ∃ (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PX),
      (∀ s x, g.onVertex s (f.onVertex s x) = x) ∧
      (∀ s y, f.onVertex s (g.onVertex s y) = y) ∧
      ∀ i, f.onVertex (v i) ((pX.iso (v i)).symm (T.E.realize ⟨lab i, xs i, hx i⟩)) =
        (pY.iso (v i)).symm (T.E.realize ⟨lab i, ys i, hy i⟩) := by
  obtain ⟨f, g, hgf, hfg, hf⟩ := pX.exists_inverse_arrows pY hXY hYX hd hd' b t
  refine ⟨f, g, hgf, hfg, fun i => ?_⟩
  apply (pY.iso (v i)).injective
  rw [hf]
  simp only [Language.Equiv.apply_symm_apply]
  rw [T.E.realize_map]
  congr 1
  exact SupportTerm.ext_of_label_eq rfl (hmatch i)

end TiledPresentation
end AEC
