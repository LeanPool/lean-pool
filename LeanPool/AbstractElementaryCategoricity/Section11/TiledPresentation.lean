/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledEmbedding
public import LeanPool.AbstractElementaryCategoricity.Section11.PointedOrderTemplate
public import LeanPool.AbstractElementaryCategoricity.Section11.PointedSystem

/-!
# Tiled presentations (Proposition 11.6)

aec.tex 4388: "The order template E gives a presentation in G_L as follows. ... In vertex s retain
the initial order, all buffers, and just the tiles with labels t ⊆ s."; 4406 "Let I_s be the
indicated suborder and set X_s = E(I_s), using the literal embeddings supplied by Theorem 2.6. ...
The models have size µ and are strongly included according to their labels. ... Its unchanged term
pattern carries the same pointed model in every vertex"; 4422 "Underlying K-diagrams remain natural
because the entire system was obtained by designated term subcollections of the single template E."

`TiledPresentation T d PX`: the pointed geometric system `X` is presented by the template on the
tiled orders `d`: each vertex `X_s` is identified with `E(I_s)`, the inclusions of `X` with the
literal embeddings `E(I_s ⊆ I_t)`, and the copy of `M₀` with the fixed copy in `E(J₀)` carried by
`E(J₀ ⊆ I_s)`. The pieces of `X` are not part of the presentation (aec.tex 4332 "The basis
partition witnesses the definition; it is not named in the system structure"; 4408 "Choose a
relative basis H_s").

**Interpretation, not a repair (Dec 8).** "set X_s = E(I_s)" is read up to a `K.τ`-isomorphism of
each vertex commuting with the inclusions and the pointed copies, so that the presentation
property is a property of an object of `G_L`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}

/-- **Tiled presentation** (Proposition 11.6, aec.tex 4388, 4406). -/
structure TiledPresentation (T : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))}
    {σ : ActiveLabel L ↪ ℕ} (d : TiledOrders T.J₀ σ) {X : GeometricSystem K n L}
    (PX : X.IsPointed D) where
  /-- Identify each face model with the order presentation for its tiled vertex order. -/
  iso : ∀ s, (X.vertex s).carrier ≃[K.τ] (T.E.obj (d.Vertex s)).carrier
  comm : ∀ {s t : Finset (Fin n)} (h : s ⊆ t) (x : (X.vertex s).carrier),
    iso t (X.le h x) = T.E.map (d.incl h) (iso s x)
  pointed : ∀ s (a : D.M0.carrier), iso s (PX.copy s a) = T.E.map (d.initIncl s) (T.copy a)

end
end AEC
