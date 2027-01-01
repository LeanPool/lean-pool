/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Dirichlet

/-!
# Elementary Whitney transformations

Graphical constructions underlying Whitney 2-isomorphism.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

section IsolatedVertices

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- A vertex is isolated when it is incident to no indexed edge. -/
def whitneyIsolated (G : Network V E) (v : V) : Prop :=
  ∀ e : E, G.tail e ≠ v ∧ G.head e ≠ v

/-- Removal of all isolated vertices, preserving the original edge type. -/
noncomputable def whitneyRemoveIsolated (G : Network V E) :
    Network {v : V // ¬ whitneyIsolated G v} E where
  tail e := ⟨G.tail e, fun h => (h e).1 rfl⟩
  head e := ⟨G.head e, fun h => (h e).2 rfl⟩

noncomputable instance (G : Network V E) : Fintype {v : V // ¬ whitneyIsolated G v} :=
  Fintype.ofFinite _

end IsolatedVertices

section WhitneyIdentification

variable {V E : Type*} [DecidableEq V]

/-- Identify b with a, leaving every other vertex unchanged. -/
def whitneyIdentifyVertex (a b : V) (hab : a ≠ b) (v : V) :
    {w : V // w ≠ b} :=
  if h : v = b then ⟨a, hab⟩ else ⟨v, h⟩

/-- Vertex identification without adding or removing indexed edges. -/
def whitneyIdentify (G : Network V E) (a b : V) (hab : a ≠ b) :
    Network {w : V // w ≠ b} E where
  tail e := whitneyIdentifyVertex a b hab (G.tail e)
  head e := whitneyIdentifyVertex a b hab (G.head e)

theorem whitneyIdentifyVertex_eq_iff (a b : V) (hab : a ≠ b)
    (u v : V) :
    whitneyIdentifyVertex a b hab u = whitneyIdentifyVertex a b hab v ↔
      u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  by_cases hu : u = b <;> by_cases hv : v = b <;>
    simp [whitneyIdentifyVertex, hu, hv, Subtype.ext_iff]; aesop

end WhitneyIdentification
section WhitneySplitting

variable {V E : Type*} [DecidableEq V]

/-- A vertex splitting is the inverse of an identification across distinct components. -/
def whitneyIsSplit (G : Network {v : V // v ≠ b} E)
    (H : Network V E) (a : V) (hne : a ≠ b) : Prop :=
  ¬ H.Reaches a b ∧ whitneyIdentify H a b hne = G

variable [Fintype V] [Fintype E] [DecidableEq E]

end WhitneySplitting

section WhitneyGluing

variable {A B E F : Type*} [DecidableEq B]

/-- Common vertex type of the direct and crossed gluings. -/
abbrev WhitneyGluedVertices (b₀ b₁ : B) : Type _ :=
  A ⊕ {v : B // v ≠ b₀ ∧ v ≠ b₁}

/-- Embed the second piece, identifying its two contacts with those of the first. -/
def whitneyGlueRight (a₀ a₁ : A) (b₀ b₁ : B) (v : B) :
    WhitneyGluedVertices (A := A) b₀ b₁ :=
  if h₀ : v = b₀ then Sum.inl a₀
  else if h₁ : v = b₁ then Sum.inl a₁
  else Sum.inr ⟨v, h₀, h₁⟩

/-- Glue two disjoint indexed networks along two prescribed contacts. -/
def whitneyGlue (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) :
    Network (WhitneyGluedVertices (A := A) b₀ b₁) (E ⊕ F) where
  tail := Sum.elim (fun e => Sum.inl (P.tail e))
    (fun f => whitneyGlueRight a₀ a₁ b₀ b₁ (Q.tail f))
  head := Sum.elim (fun e => Sum.inl (P.head e))
    (fun f => whitneyGlueRight a₀ a₁ b₀ b₁ (Q.head f))

/-- Direct Whitney gluing. -/
def whitneyDirect (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) :=
  whitneyGlue P Q a₀ a₁ b₀ b₁

/-- Crossed Whitney gluing, exchanging the contacts of the second piece. -/
def whitneyCrossed (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) :=
  whitneyGlue P Q a₁ a₀ b₀ b₁

theorem whitneyGlueRight_contact₀ (a₀ a₁ : A) (b₀ b₁ : B) :
    whitneyGlueRight a₀ a₁ b₀ b₁ b₀ = Sum.inl a₀ := by
  simp [whitneyGlueRight]

theorem whitneyGlueRight_contact₁ (a₀ a₁ : A) (b₀ b₁ : B)
    (hb : b₀ ≠ b₁) :
    whitneyGlueRight a₀ a₁ b₀ b₁ b₁ = Sum.inl a₁ := by
  simp [whitneyGlueRight, Ne.symm hb]

end WhitneyGluing
section WhitneyGluingGeometry

variable {A B : Type*} [DecidableEq B]

theorem whitneyGlueRight_inl_iff (a₀ a₁ a : A)
    (b₀ b₁ v : B) (hb : b₀ ≠ b₁) :
    whitneyGlueRight a₀ a₁ b₀ b₁ v = Sum.inl a ↔
      (v = b₀ ∧ a₀ = a) ∨ (v = b₁ ∧ a₁ = a) := by
  by_cases h₀ : v = b₀
  · simp [whitneyGlueRight, h₀, hb]
  · by_cases h₁ : v = b₁
    · subst v
      simp [whitneyGlueRight, h₀]
    · simp [whitneyGlueRight, h₀, h₁]

theorem whitneyGlueRight_inr_iff (a₀ a₁ : A)
    (b₀ b₁ v : B) (w : {z : B // z ≠ b₀ ∧ z ≠ b₁}) :
    whitneyGlueRight a₀ a₁ b₀ b₁ v = Sum.inr w ↔ v = w.val := by
  by_cases h₀ : v = b₀
  · simp [whitneyGlueRight, h₀, Ne.symm w.property.1]
  · by_cases h₁ : v = b₁
    · subst v
      simp [whitneyGlueRight, h₀, Ne.symm w.property.2]
    · simp [whitneyGlueRight, h₀, h₁, Subtype.ext_iff]

theorem whitneyGlueRight_injective (a₀ a₁ : A)
    (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    Function.Injective (whitneyGlueRight a₀ a₁ b₀ b₁) := by
  intro u v huv
  by_cases h₀ : u = b₀
  · subst u
    rw [whitneyGlueRight_contact₀] at huv
    have h := (whitneyGlueRight_inl_iff a₀ a₁ a₀ b₀ b₁ v hb).mp huv.symm
    rcases h with h | h
    · exact h.1.symm
    · exact (ha h.2.symm).elim
  · by_cases h₁ : u = b₁
    · subst u
      rw [whitneyGlueRight_contact₁ a₀ a₁ b₀ b₁ hb] at huv
      have h := (whitneyGlueRight_inl_iff a₀ a₁ a₁ b₀ b₁ v hb).mp huv.symm
      rcases h with h | h
      · exact (ha h.2).elim
      · exact h.1.symm
    · have hu : whitneyGlueRight a₀ a₁ b₀ b₁ u =
          Sum.inr (⟨u, h₀, h₁⟩ : {z : B // z ≠ b₀ ∧ z ≠ b₁}) := by
        simp [whitneyGlueRight, h₀, h₁]
      rw [hu] at huv
      exact ((whitneyGlueRight_inr_iff a₀ a₁ b₀ b₁ v ⟨u, h₀, h₁⟩).mp huv.symm).symm

end WhitneyGluingGeometry

end Theorie.Reseaux
