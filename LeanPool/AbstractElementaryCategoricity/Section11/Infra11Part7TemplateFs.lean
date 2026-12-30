/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.PresentationClause
public import LeanPool.AbstractElementaryCategoricity.Section4.UniformTesting

/-!
- result: Proposition 11.7, term presentations (Stage B3): pattern clauses from substitution
- source: source/openai-tex/build/sections/05-working-schemes.tex:61-65
- source: source/openai-tex/build/sections/11-geometric-systems.tex:480-481

For a term template `F`, labels realized surjectively and compatibly with substitution along
order embeddings (`realize_map`) already determine the two pattern clauses of
`TermTemplate.FiniteSupport`: two position lists with the same order and equality pattern are
identified by two order embeddings into an amalgam (`exists_amalgam_of_pattern`), and the vertex
maps of `F` on these embeddings are `K.τ`-embeddings commuting with the specified maps.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Order amalgamation of a pattern.** Two families of positions of a linear order with the
same order and equality pattern are identified by two order embeddings into one linear order. -/
theorem exists_amalgam_of_pattern {I J : Type u} [LinearOrder I] [LinearOrder J] {ι : Type*}
    (p : ι → I) (q : ι → J) (hlt : ∀ i j, p i < p j ↔ q i < q j) :
    ∃ (Lo : Type u) (_ : LinearOrder Lo) (F : I ↪o Lo) (H : J ↪o Lo), ∀ i, F (p i) = H (q i) := by
  classical
  have heq : ∀ i j, p i = p j → q i = q j := fun i j h => by
    rcases lt_trichotomy (q i) (q j) with h' | h' | h'
    · exact absurd ((hlt i j).mpr h') (by rw [h]; exact lt_irrefl _)
    · exact h'
    · exact absurd ((hlt j i).mpr h') (by rw [h]; exact lt_irrefl _)
  let X : Type u := ↥(Set.range p)
  have hsel : ∀ x : X, ∃ i, p i = x.val := fun x => x.property
  have hq : ∀ (x : X) i, p i = x.val → q (Classical.choose (hsel x)) = q i := fun x i hi =>
    heq _ _ ((Classical.choose_spec (hsel x)).trans hi.symm)
  let f : X ↪o J := OrderEmbedding.ofStrictMono (fun x => q (Classical.choose (hsel x))) (by
    intro x y hxy
    change q _ < q _
    rw [← hlt, Classical.choose_spec (hsel x), Classical.choose_spec (hsel y)]
    exact hxy)
  obtain ⟨Lo, lin, F, H, hFH⟩ :=
    exists_linearOrder_amalgam (OrderEmbedding.subtype (fun x : I => x ∈ Set.range p)) f
  refine ⟨Lo, lin, F, H, fun i => ?_⟩
  have h := hFH ⟨p i, i, rfl⟩
  have h2 : f ⟨p i, i, rfl⟩ = q i := hq ⟨p i, i, rfl⟩ i rfl
  rw [h2] at h
  exact h

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **Finite-support term data from substitution** (Definition 5.2(2)). Labels realized
surjectively and naturally under substitution along order embeddings evaluate equality, the
symbols and the specified maps from the labels and the order and equality pattern of the
positions used: the two position lists are amalgamated, and `F` of the two embeddings are
`K.τ`-embeddings commuting with the specified maps. -/
def TermTemplate.FiniteSupport.ofSubstitution (F : TermTemplate K S)
    (Lab : S.Vertex → Type u) (arity : ∀ v, Lab v → ℕ)
    (realize : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (v : S.Vertex),
      SupportTerm (Lab v) (arity v) I → ((F.present I).obj v).carrier)
    (realize_surjective : ∀ {I : Type u} [LinearOrder I] [Nonempty I] (v : S.Vertex),
      Function.Surjective (realize (I := I) v))
    (realize_map : ∀ {I J : Type u} [LinearOrder I] [LinearOrder J] [Nonempty I] [Nonempty J]
      (f : I ↪o J) (v : S.Vertex) (t : SupportTerm (Lab v) (arity v) I),
      (F.onOrder f).onVertex v (realize v t) =
        realize v ⟨t.label, f ∘ t.pos, f.strictMono.comp t.increasing⟩) :
    F.FiniteSupport where
  Lab := Lab
  arity := arity
  realize := realize
  realize_surjective := realize_surjective
  realize_map := realize_map
  pattern_vertex := by
    intro I _ _ v n t s hlabel heq hlt
    obtain ⟨Lo, lin, A, B, hAB⟩ := exists_amalgam_of_pattern
      (ι := Σ i : Fin n, Fin (arity v (t i).label))
      (fun x => (t x.1).pos x.2)
      (fun x => (s x.1).pos (Fin.cast (congrArg (arity v) (hlabel x.1)) x.2))
      (fun x y => hlt x.1 y.1 x.2 y.2)
    have : Nonempty Lo := ⟨A (Classical.arbitrary I)⟩
    let φ := (F.onOrder A).onVertex v
    let ψ := (F.onOrder B).onVertex v
    have key : ∀ i, φ (realize v (t i)) = ψ (realize v (s i)) := by
      intro i
      change (F.onOrder A).onVertex v (realize v (t i)) = (F.onOrder B).onVertex v (realize v (s i))
      rw [realize_map, realize_map]
      congr 1
      exact SupportTerm.ext_of_label_eq (hlabel i) (fun a => hAB ⟨i, a⟩)
    have hφf : ∀ {k} (f : K.τ.Functions k) (x : Fin k → ((F.present I).obj v).carrier),
        φ (Language.Structure.funMap f x) = Language.Structure.funMap f (fun a => φ (x a)) :=
      fun f x => φ.map_fun f x
    have hψf : ∀ {k} (f : K.τ.Functions k) (x : Fin k → ((F.present I).obj v).carrier),
        ψ (Language.Structure.funMap f x) = Language.Structure.funMap f (fun a => ψ (x a)) :=
      fun f x => ψ.map_fun f x
    refine ⟨fun i j => ?_, fun f idx j => ?_, fun f₁ f₂ idx₁ idx₂ => ?_, fun r idx => ?_⟩
    · rw [← φ.injective.eq_iff, ← ψ.injective.eq_iff (a := realize v (s i)), key, key]
    · rw [← φ.injective.eq_iff, ← ψ.injective.eq_iff (b := realize v (s j)), hφf, hψf, key]
      simp only [key]
    · rw [← φ.injective.eq_iff, ← ψ.injective.eq_iff
        (a := Language.Structure.funMap f₁ fun a => realize v (s (idx₁ a))), hφf, hφf, hψf, hψf]
      simp only [key]
    · rw [← φ.map_rel r, ← ψ.map_rel r]
      simp only [Function.comp_def, key]
  pattern_edge := by
    intro I _ _ i j h a b p p' q q' hp hp' hq hq' hpat
    obtain ⟨Lo, lin, A, B, hAB⟩ := exists_amalgam_of_pattern
      (ι := Fin (arity i a) ⊕ Fin (arity j b)) (Sum.elim p q) (Sum.elim p' q') (by
        rintro (x | x) (y | y)
        · simp only [Sum.elim_inl]
          rw [hp.lt_iff_lt, hp'.lt_iff_lt]
        · exact (hpat x y).2.1
        · exact (hpat y x).2.2
        · simp only [Sum.elim_inr]
          rw [hq.lt_iff_lt, hq'.lt_iff_lt])
    have : Nonempty Lo := ⟨A (Classical.arbitrary I)⟩
    have h1 : ∀ (c : Lab i) (r : Fin (arity i c) → I) (hr : StrictMono r)
        (d : Lab j) (r' : Fin (arity j d) → I) (hr' : StrictMono r') (C : I ↪o Lo),
        ((F.present I).edge h (realize i ⟨c, r, hr⟩) = realize j ⟨d, r', hr'⟩ ↔
          (F.present Lo).edge h (realize i ⟨c, C ∘ r, C.strictMono.comp hr⟩) =
            realize j ⟨d, C ∘ r', C.strictMono.comp hr'⟩) := by
      intro c r hr d r' hr' C
      rw [← ((F.onOrder C).onVertex j).injective.eq_iff, realize_map]
      have hc := DFunLike.congr_fun ((F.onOrder C).comm h) (realize i ⟨c, r, hr⟩)
      simp only [Language.Embedding.comp_apply] at hc
      rw [hc, realize_map]
    rw [h1 a p hp b q hq A, h1 a p' hp' b q' hq' B]
    have e1 : (⟨a, A ∘ p, A.strictMono.comp hp⟩ : SupportTerm (Lab i) (arity i) Lo) =
        ⟨a, B ∘ p', B.strictMono.comp hp'⟩ :=
      SupportTerm.ext_of_label_eq rfl (fun x => hAB (Sum.inl x))
    have e2 : (⟨b, A ∘ q, A.strictMono.comp hq⟩ : SupportTerm (Lab j) (arity j) Lo) =
        ⟨b, B ∘ q', B.strictMono.comp hq'⟩ :=
      SupportTerm.ext_of_label_eq rfl (fun x => hAB (Sum.inr x))
    rw [e1, e2]

end
end AEC
