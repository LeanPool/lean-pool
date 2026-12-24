/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledPresentation
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114
public import LeanPool.AbstractElementaryCategoricity.Section11.GLRichExtension

/-!
# The clauses of Proposition 11.6 (Tiled presentations)

aec.tex 4388: "Proposition 11.6 (Tiled presentations). Let L be admissible and let µ be
sufficiently large for the pointed pregeometry and the no-proper-pair conclusion. The order
template E gives a presentation in G_L as follows. [...] Every tile and buffer is a dense linear
order without endpoints of size µ. In vertex s retain the initial order, all buffers, and just the
tiles with labels t ⊆ s. These presentations have the following properties.
1. Each active relative piece has rank µ.
2. Order embeddings of the corresponding tiles and buffers, fixing the initial pointed data, induce
   arrows, including between different eligible levels.
3. A presentation has an extension by an arrow gaining µ independent complementary coordinates at
   every active label simultaneously.
4. Tiles may be chosen with µ pairwise disjoint convex substrips, each of size µ. Further
   insertions of such substrips preserve the preceding assertions and the naturalness of the
   underlying K-diagrams.
No categoricity assumption about G_L is used here."

**Interpretation, not a repair (Dec 8).**
- "gives a presentation in G_L" (`Prop116Presents`): for every tiled datum at `µ` there is a
  pointed system uniform at `µ` presented by it; 4406 "The models have size µ" is recorded as
  `Model.card (X.vertex s) = µ`.
- (1) "relative piece" is a basis of `P(X_s)` over `D_s(X)` (Lemma 11.4, 4356 "choose any basis B_s
  of P(X_s) over D_s(X)"; `GeometricSystem.IsRelBasis`); its rank is its cardinality.
- (2) the induced arrow is an arrow of `G_L` (`PointedSystemMap`, 4338) whose vertex maps are the
  literal maps `E(I_s ↪ I'_s)` (4418 "identifying the source with its image").
- (3) the extension is a piece-carrying arrow (`GeometricArrow`) from the presentation with *any*
  chosen pieces (4420 "The preceding arrow assertion allows any old pieces to extend"), whose
  complementary pieces (Proposition 11.6 / Definition 11.8, 4456) have size `µ` at every active
  label (`GeometricArrow.IsRichExtension`), to a presentation of enlarged tiles (4420 "enlarge all
  tiles with µ fresh points and, if desired, enlarge the buffers").
- (4) the strip clause is the existence of a tile at `µ` with `µ` pairwise disjoint convex
  (`OrdConnected`) substrips of size `µ` (4422). "Further insertions of such substrips preserve the
  preceding assertions": clauses (1)–(3) are stated for every tiled datum at `µ`, so they apply to
  the enlarged tiles; the naturalness of the K-diagrams is built into `TiledPresentation` (vertices
  and inclusions are `E(I_s)` and `E(I_s ⊆ I_t)` of the single template, 4422).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}

/-- Proposition 11.6, presentation: every tiled datum at `µ` presents an object of `G_L` at `µ`
(aec.tex 4388 "The order template E gives a presentation in G_L"; 4406). -/
def Prop116Presents (T : PointedOrderTemplate D) (n : ℕ) (L : Set (Finset (Fin n)))
    (μ : Cardinal.{u}) : Prop :=
  ∀ (σ : ActiveLabel L ↪ ℕ) (d : TiledOrders T.J₀ σ), d.IsAt μ →
    ∃ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ ∧
      (∀ s, Model.card (X.vertex s) = μ) ∧ Nonempty (TiledPresentation T d PX)

/-- Proposition 11.6(1): "Each active relative piece has rank µ." -/
def Prop116Rank (T : PointedOrderTemplate D) (n : ℕ) (L : Set (Finset (Fin n)))
    (μ : Cardinal.{u}) : Prop :=
  ∀ (σ : ActiveLabel L ↪ ℕ) (d : TiledOrders T.J₀ σ), d.IsAt μ →
    ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), Nonempty (TiledPresentation T d PX) →
      ∀ s (_hs : s ∈ L) (B : Set (X.vertex s).carrier), X.IsRelBasis s B → #B = μ

/-- Proposition 11.6(2): "Order embeddings of the corresponding tiles and buffers, fixing the
initial pointed data, induce arrows, including between different eligible levels." -/
def Prop116Arrows (T : PointedOrderTemplate D) (n : ℕ) (L : Set (Finset (Fin n)))
    (μ ν : Cardinal.{u}) : Prop :=
  ∀ (σ : ActiveLabel L ↪ ℕ) (d d' : TiledOrders T.J₀ σ), d.IsAt μ → d'.IsAt ν →
    ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (pX : TiledPresentation T d PX) (pY : TiledPresentation T d' PY)
      (e : TiledOrders.Embedding d d'),
      ∃ f : PointedSystemMap PX PY, ∀ s (x : (X.vertex s).carrier),
        pY.iso s (f.onVertex s x) = T.E.map (e.vertexMap s) (pX.iso s x)

/-- Proposition 11.6(3): "A presentation has an extension by an arrow gaining µ independent
complementary coordinates at every active label simultaneously." -/
def Prop116Rich (T : PointedOrderTemplate D) (n : ℕ) (L : Set (Finset (Fin n)))
    (μ : Cardinal.{u}) : Prop :=
  ∀ (σ : ActiveLabel L ↪ ℕ) (d : TiledOrders T.J₀ σ), d.IsAt μ →
    ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D) (pX : TiledPresentation T d PX),
      ∃ (d' : TiledOrders T.J₀ σ) (e : TiledOrders.Embedding d d') (Y : GeometricSystem K n L)
        (PY : Y.IsPointed D) (pY : TiledPresentation T d' PY) (g : GeometricArrow K X Y),
        d'.IsAt μ ∧ Y.UniformAt μ ∧ g.IsPointed PX PY ∧ g.IsRichExtension μ ∧
          ∀ s (x : (X.vertex s).carrier),
            pY.iso s (g.onVertex s x) = T.E.map (e.vertexMap s) (pX.iso s x)

/-- Proposition 11.6(4): "Tiles may be chosen with µ pairwise disjoint convex substrips, each of
size µ." -/
def Prop116Strips (μ : Cardinal.{u}) : Prop :=
  ∃ (Tl : Type u) (_ : LinearOrder Tl), DenselyOrdered Tl ∧ NoMinOrder Tl ∧ NoMaxOrder Tl ∧
    #Tl = μ ∧ ∃ (ι : Type u) (V : ι → Set Tl), #ι = μ ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ ∀ i, (V i).OrdConnected ∧ #(V i) = μ

end
end AEC
