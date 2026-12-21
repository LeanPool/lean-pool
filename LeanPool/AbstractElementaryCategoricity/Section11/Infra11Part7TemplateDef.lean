/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7TemplateFs
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7TemplateOrders
public import LeanPool.AbstractElementaryCategoricity.Section11.PointedOrderTemplate
public import LeanPool.AbstractElementaryCategoricity.Section11.GLShape
public import LeanPool.AbstractElementaryCategoricity.Section3.UniformOrbitBound

/-!
- result: Proposition 11.7, term presentations (Stage B3): the term template of `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:392-393
- source: source/openai-tex/build/sections/11-geometric-systems.tex:230-235
- source: source/openai-tex/build/sections/05-working-schemes.tex:58-66

`glTemplate T σ` is the term template on the shape `glShape n`: for an index order `I`, the vertex
`s` is `E(I_s)` for the suborder `I_s` of the tiled order `glTiled I` retained at `s`, the
specified maps are `E(I_s ⊆ I_t)`, and an order embedding `f : I ↪o J` acts by `E` of the induced
embeddings of the retained suborders.

`glFiniteSupport T σ` is its finite-support term data. A label at vertex `s` of arity `m` is an
element of `E` of the suborder retained at `s` in the tiled order of the finite order `Fin m`;
applied to an increasing list `p : Fin m → I` it is the image of that element under `E` of the
substitution `p`. Every element of `E(I_s)` is such a value, since an `E`-term uses finitely many
positions and each position of `glTiled I` uses at most one element of `I`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
  {L : Set (Finset (Fin n))}

/-- **The term template of `G_L`** (Proposition 11.6, Definition 5.2(2)): `F(I)_s = E(I_s)` for
the tiled order of `I`, with `E` of the inclusions and of the substitutions. -/
def glTemplate (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) :
    TermTemplate K (glShape n) where
  present I _ _ :=
    { obj := fun v => T.E.obj ((glTiled T.J₀ σ I).Vertex v.down)
      inK := fun _v => orderPresentation_obj_mem T.E _
      edge := fun {_i _j} h => T.E.map ((glTiled T.J₀ σ I).incl h)
      edge_strong := fun _h => T.E.map_strong _ }
  onOrder {I J} _ _ _ _ f :=
    { onVertex := fun v => T.E.map ((glTiledEmb T.J₀ σ f).vertexMap v.down)
      onVertex_strong := fun _v => T.E.map_strong _
      comm := fun {i j} h =>
        ((T.E.map_comp ((glTiled T.J₀ σ I).incl h)
            ((glTiledEmb T.J₀ σ f).vertexMap j.down)).symm.trans
          (congrArg (fun e => T.E.map e) ((glTiledEmb T.J₀ σ f).vertexMap_incl h))).trans
          (T.E.map_comp ((glTiledEmb T.J₀ σ f).vertexMap i.down) ((glTiled T.J₀ σ J).incl h)) }
  onOrder_id := fun {_I} _ _ v x =>
    (congrArg (fun e => T.E.map e x) (glTiledEmb_vertexMap_refl σ v.down)).trans
      (congrArg (fun e : Language.Embedding K.τ _ _ => e x) T.E.map_id)
  onOrder_comp := fun {_I _J _P} _ _ _ _ _ _ f g v x =>
    (congrArg (fun e => T.E.map e x) (glTiledEmb_vertexMap_trans σ f g v.down)).trans
      (congrArg (fun e : Language.Embedding K.τ _ _ => e x)
        (T.E.map_comp ((glTiledEmb T.J₀ σ f).vertexMap v.down)
          ((glTiledEmb T.J₀ σ g).vertexMap v.down)))


/-- **Labels** (Definition 5.2(2)): a label of arity `m` at vertex `s` is an element of `E` of
the suborder retained at `s` in the tiled order of the finite order `Fin m`. -/
def glLab (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) (v : (glShape.{u} n).Vertex) :
    Type u :=
  Σ m : ℕ, (T.E.obj ((glTiled T.J₀ σ (FinU.{u} m)).Vertex v.down)).carrier

/-- The arity of a label. -/
def glArity (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) (v : (glShape.{u} n).Vertex) :
    glLab T σ v → ℕ := fun l => l.1

/-- **A label applied to a finite increasing list** (Definition 5.2(2)): the image of the label
under `E` of the substitution of the list. -/
def glRealize (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) {I : Type u} [LinearOrder I]
    [Nonempty I] (v : (glShape.{u} n).Vertex)
    (t : SupportTerm (glLab T σ v) (glArity T σ v) I) :
    (((glTemplate T σ).present I).obj v).carrier :=
  T.E.map ((glTiledEmb T.J₀ σ (finUEmb (m := t.label.1) t.pos t.increasing)).vertexMap v.down)
    t.label.2

/-- Every element of `F(I)_s` is a label applied to a finite increasing list from `I`. -/
theorem glRealize_surjective (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) {I : Type u}
    [LinearOrder I] [Nonempty I] (v : (glShape.{u} n).Vertex) :
    Function.Surjective (glRealize T σ (I := I) v) := by
  intro y
  obtain ⟨⟨ℓ, q, hq⟩, hy⟩ := T.E.realize_surjective (I := (glTiled T.J₀ σ I).Vertex v.down) y
  obtain ⟨m, p, hp, q', hq'⟩ := glTiled_exists_factor (J₀ := T.J₀) σ v.down q
  have hmono : StrictMono q' := by
    intro a b hab
    have h := hq hab
    rw [← hq' a, ← hq' b] at h
    exact ((glTiledEmb T.J₀ σ (finUEmb p hp)).vertexMap v.down).lt_iff_lt.mp h
  refine ⟨⟨⟨m, T.E.realize ⟨ℓ, q', hmono⟩⟩, p, hp⟩, ?_⟩
  rw [← hy]
  change T.E.map ((glTiledEmb T.J₀ σ (finUEmb p hp)).vertexMap v.down)
    (T.E.realize ⟨ℓ, q', hmono⟩) = _
  rw [T.E.realize_map]
  congr 1
  exact SupportTerm.ext_of_label_eq rfl (fun a => hq' a)

/-- Substitution of positions along an order embedding is `F(f)`. -/
theorem glRealize_map (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) {I J : Type u}
    [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J] (f : I ↪o J)
    (v : (glShape.{u} n).Vertex) (t : SupportTerm (glLab T σ v) (glArity T σ v) I) :
    ((glTemplate T σ).onOrder f).onVertex v (glRealize T σ v t) =
      glRealize T σ v ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩ := by
  have h1 := congrArg
    (fun e : FinU.{u} t.label.1 ↪o J => T.E.map ((glTiledEmb T.J₀ σ e).vertexMap v.down) t.label.2)
    (finUEmb_trans (m := t.label.1) t.pos t.increasing f)
  have h2 := congrArg (fun e => T.E.map e t.label.2)
    (glTiledEmb_vertexMap_trans σ (finUEmb (m := t.label.1) t.pos t.increasing) f v.down)
  have h3 := congrArg (fun e : Language.Embedding K.τ _ _ => e t.label.2)
    (T.E.map_comp
      ((glTiledEmb T.J₀ σ (finUEmb (m := t.label.1) t.pos t.increasing)).vertexMap v.down)
      ((glTiledEmb T.J₀ σ f).vertexMap v.down))
  exact (h1.symm.trans (h2.trans h3)).symm

/-- **The finite-support term data of the template of `G_L`** (Definition 5.2(2)). The pattern
clauses follow from substitution and order amalgamation
(`TermTemplate.FiniteSupport.ofSubstitution`). -/
def glFiniteSupport (T : PointedOrderTemplate D) (σ : ActiveLabel L ↪ ℕ) :
    (glTemplate (n := n) T σ).FiniteSupport :=
  TermTemplate.FiniteSupport.ofSubstitution (glTemplate T σ) (glLab T σ) (glArity T σ)
    (fun v t => glRealize T σ v t) (fun v => glRealize_surjective T σ v)
    (fun f v t => glRealize_map T σ f v t)

end
end AEC
