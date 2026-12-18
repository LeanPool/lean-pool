/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75Match

/-!
# Hole tip `infra_75_equiv_family_commutes`

The vertexwise language isomorphisms of a covered chain commute with the specified arrows
of the two systems. That is the working-package criterion that makes the family a system arrow.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_75_equiv_family_commutes {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (C : CoveredChain W incl incl₂ b b₂)
    (e : (v : S.Vertex) → ((W.asSystem hμ Y).obj v).carrier ≃[K.τ]
      ((W.asSystem hμ Y₂).obj v).carrier)
    (he : ∀ v n (p : ((W.asSystem hμ Y).obj v).carrier × ((W.asSystem hμ Y₂).obj v).carrier),
      p ∈ C.R v n → e v p.1 = p.2) :
    ∀ {i j} (h : S.specified i j),
      ((e j).toEmbedding).comp ((W.asSystem hμ Y).edge h) =
        ((W.asSystem hμ Y₂).edge h).comp ((e i).toEmbedding) := by
  intro i j h
  ext x
  obtain ⟨n, z, hz⟩ := C.tot i x
  obtain ⟨m, hm⟩ := C.intertwine h x z ⟨n, hz⟩
  have hx : (e i) x = z := by
    simpa using he i n (x, z) hz
  have hy : (e j) ((W.asSystem hμ Y).edge h x) = (W.asSystem hμ Y₂).edge h z := by
    simpa using he j m
      ((W.asSystem hμ Y).edge h x, (W.asSystem hμ Y₂).edge h z) hm
  simp only [Language.Embedding.comp_apply]
  change (e j) ((W.asSystem hμ Y).edge h x) =
    (W.asSystem hμ Y₂).edge h ((e i) x)
  rw [hy, hx]

end
end AEC
