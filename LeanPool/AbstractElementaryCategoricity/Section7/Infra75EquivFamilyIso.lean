/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75EquivFamilyCommutes
public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit

/-!
# Hole tip `infra_75_equiv_family_iso`

A family of language isomorphisms, one per vertex, coming from a covered chain of partial
matches, is a structural isomorphism of the two systems over the base and fixes the
bounded data, once the family commutes with the specified arrows.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The only recognition of structural isomorphisms needed at the union of the
back-and-forth: the bijection commutes with two permitted inclusions of the same base. -/
def RecognizesIsoOverBase {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) : Prop :=
  ∀ {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Y Z : W.Object μ hμ}
    (i : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (j : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (f : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ Z)),
    W.permitted X Y i → W.permitted X Z j → SystemArrow.comp i f = j →
    (∀ v, Function.Bijective (f.onVertex v)) → W.IsStructIso Y Z f


theorem infra_75_equiv_family_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (hiso : RecognizesIsoOverBase W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y Y₂ : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    (incl₂ : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y₂))
    (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
    {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b₂ : bIdx → Occurrence K S (W.asSystem hμ Y₂))
    (C : CoveredChain W incl incl₂ b b₂)
    (e : (v : S.Vertex) → ((W.asSystem hμ Y).obj v).carrier ≃[K.τ]
      ((W.asSystem hμ Y₂).obj v).carrier)
    (he : ∀ v n (p : ((W.asSystem hμ Y).obj v).carrier × ((W.asSystem hμ Y₂).obj v).carrier),
      p ∈ C.R v n → e v p.1 = p.2) :
    ∃ φ : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ Y₂),
      W.IsStructIso (X := Y) (Y := Y₂) φ ∧
      SystemArrow.comp incl φ = incl₂ ∧
      ∀ i, φ.mapOcc (b i) = b₂ i := by
  have hcomm : ∀ {i j} (h : S.specified i j),
      ((e j).toEmbedding).comp ((W.asSystem hμ Y).edge h) =
        ((W.asSystem hμ Y₂).edge h).comp ((e i).toEmbedding) :=
    infra_75_equiv_family_commutes incl incl₂ b b₂ C e he
  let φ : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ Y₂) :=
    { onVertex := fun v => (e v).toEmbedding
      onVertex_strong := fun v => strong_of_equiv K (e v) ((W.asSystem hμ Y).inK v)
      comm := hcomm }
  have hbase : SystemArrow.comp incl φ = incl₂ := by
    apply SystemArrow.ext
    intro v
    ext x
    obtain ⟨n, hn⟩ := C.base v x
    exact he v n (incl.onVertex v x, incl₂.onVertex v x) hn
  refine ⟨φ, hiso incl incl₂ φ hincl hincl₂ hbase (fun v => (e v).bijective), hbase, ?_⟩
  · intro i
    obtain ⟨hvert, n, hmem⟩ := C.mark i
    have happly := he (b i).1 n
      ((b i).2,
        cast (congrArg (fun v => ((W.asSystem hμ Y₂).obj v).carrier) hvert.symm) (b₂ i).2)
      hmem
    have happly' : (e (b i).1) (b i).2 =
        cast (congrArg (fun v => ((W.asSystem hμ Y₂).obj v).carrier) hvert.symm) (b₂ i).2 :=
      happly
    refine Sigma.ext hvert ?_
    change ((e (b i).1) (b i).2) ≍ (b₂ i).2
    rw [happly']
    exact cast_heq _ _

end
end AEC
