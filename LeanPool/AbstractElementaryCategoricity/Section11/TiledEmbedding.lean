/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledOrders

/-!
# Embeddings of tiled orders (Proposition 11.6(2))

aec.tex 4396, Proposition 11.6(2): "Order embeddings of the corresponding tiles and buffers, fixing
the initial pointed data, induce arrows, including between different eligible levels."; 4418
"Next consider componentwise order embeddings into enlarged tiles and buffers, identifying the
source with its image."

`TiledOrders.Embedding d d'` is a family of order embeddings `B_t ↪ B'_t`, `T_t ↪ T'_t` of the
corresponding buffers and tiles; it induces the identity on the initial order and an order
embedding `I_s ↪ I'_s` of every retained suborder (`Embedding.vertexMap`).
-/

@[expose] public section

namespace AEC
section

universe u v w

open Cardinal

/-- Lexicographic sums: a pair of order embeddings induces an order embedding. -/
theorem sumLex_map_le {α β γ δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    [LinearOrder δ] (f : α ↪o γ) (g : β ↪o δ) (a b : α ⊕ β) :
    toLex (Sum.map f g a) ≤ toLex (Sum.map f g b) ↔ toLex a ≤ toLex b := by
  rcases a with a | a <;> rcases b with b | b <;> simp

/-- Lexicographic sigma types: fiberwise order embeddings induce an order embedding. -/
theorem sigmaLex_map_le {ι : Type*} [LinearOrder ι] {α β : ι → Type*} [∀ i, LinearOrder (α i)]
    [∀ i, LinearOrder (β i)] (f : ∀ i, α i ↪o β i) (i j : ι) (x : α i) (y : α j) :
    (toLex (⟨i, f i x⟩ : Σ i, β i)) ≤ toLex ⟨j, f j y⟩ ↔
      toLex (⟨i, x⟩ : Σ i, α i) ≤ toLex ⟨j, y⟩ := by
  rw [Sigma.Lex.le_def, Sigma.Lex.le_def]
  rcases eq_or_ne i j with rfl | hij
  · constructor
    · rintro (h | ⟨h', h⟩)
      · exact absurd h (lt_irrefl _)
      · exact Or.inr ⟨rfl, (f i).le_iff_le.mp h⟩
    · rintro (h | ⟨h', h⟩)
      · exact absurd h (lt_irrefl _)
      · exact Or.inr ⟨rfl, (f i).le_iff_le.mpr h⟩
  · constructor
    · rintro (h | ⟨h, -⟩)
      exacts [Or.inl h, absurd h hij]
    · rintro (h | ⟨h, -⟩)
      exacts [Or.inl h, absurd h hij]

/-- The order embedding of lexicographic sums induced by two order embeddings. -/
def sumLexEmb {α β γ δ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]
    (f : α ↪o γ) (g : β ↪o δ) : α ⊕ₗ β ↪o γ ⊕ₗ δ :=
  OrderEmbedding.ofMapLEIff (fun a => toLex (Sum.map f g (ofLex a)))
    (fun a b => sumLex_map_le f g (ofLex a) (ofLex b))

/-- The order embedding of lexicographic sigma types induced by fiberwise order embeddings. -/
def sigmaLexEmb {ι : Type*} [LinearOrder ι] {α β : ι → Type*} [∀ i, LinearOrder (α i)]
    [∀ i, LinearOrder (β i)] (f : ∀ i, α i ↪o β i) : (Σₗ i, α i) ↪o Σₗ i, β i :=
  OrderEmbedding.ofMapLEIff (fun a => toLex (⟨(ofLex a).1, f _ (ofLex a).2⟩ : Σ i, β i))
    (fun a b => sigmaLex_map_le f (ofLex a).1 (ofLex b).1 (ofLex a).2 (ofLex b).2)

namespace TiledOrders

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))} {σ : ActiveLabel L ↪ ℕ}

/-- **Embedding of tiled orders** (Proposition 11.6(2), aec.tex 4396): order embeddings of the
corresponding buffers and tiles; the initial order is fixed. -/
structure Embedding (d d' : TiledOrders J₀ σ) where
  /-- The order embedding at each buffer slot. -/
  onBuffer : ∀ i, d.buffer i ↪o d'.buffer i
  /-- The order embedding at each tile slot. -/
  onTile : ∀ i, d.tile i ↪o d'.tile i

namespace Embedding

variable {d d' : TiledOrders J₀ σ}

/-- The induced embedding of the concatenated orders (identity on the initial order). -/
def posMap (e : Embedding d d') : d.Pos ↪o d'.Pos :=
  sumLexEmb (OrderIso.refl J₀).toOrderEmbedding
    (sigmaLexEmb (fun i => sumLexEmb (e.onBuffer i) (e.onTile i)))

theorem tileOf_posMap (e : Embedding d d') (p : d.Pos) : d'.tileOf (e.posMap p) = d.tileOf p := by
  rcases hp : ofLex p with j | q
  · have : p = toLex (Sum.inl j) := by rw [← hp]; rfl
    subst this; rfl
  · have : p = toLex (Sum.inr q) := by rw [← hp]; rfl
    subst this
    rcases hq : ofLex q with ⟨i, r⟩
    have : q = toLex ⟨i, r⟩ := by rw [← hq]; rfl
    subst this
    rcases hr : ofLex r with b | x
    · have : r = toLex (Sum.inl b) := by rw [← hr]; rfl
      subst this; rfl
    · have : r = toLex (Sum.inr x) := by rw [← hr]; rfl
      subst this; rfl

/-- The induced embedding `I_s ↪ I'_s` of the suborders retained in vertex `s`. -/
def vertexMap (e : Embedding d d') (s : Finset (Fin n)) : d.Vertex s ↪o d'.Vertex s where
  toFun p := ⟨e.posMap p.val, fun i hi => p.property i (by rwa [tileOf_posMap] at hi)⟩
  inj' p q hpq := Subtype.ext (e.posMap.injective (by simpa using congrArg Subtype.val hpq))
  map_rel_iff' := e.posMap.le_iff_le

end Embedding

end TiledOrders

end
end AEC
