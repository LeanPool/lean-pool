/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7AssembleRoute
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7TemplateArrows

/-!
- result: Proposition 11.7, the presentation clause with naturality of term lists (Stages B3
  and B8 combined)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:390-395
- excerpt: "Proposition 11.6 supplies term presentations and mixed presentation arrows before
  categoricity. By the assumed categoricity, every object at an input level is isomorphic to
  its presentation." ... "Order embeddings and order amalgamation make the diagrams natural on
  term tuples, so Proposition 5.9 also applies."

The clause `HasTermPresentations` (Definition 5.2(2) and the naturality sentence of 5.2(3)) for
the scheme of the first route built on the geometric pre-scheme. The presentations, their
identifications, the substitution arrows and "every object is a presentation" are the term
presentations of the pre-scheme (`GLPreScheme.TermPresentations`). Naturality is
`TermPresentations.natural_of_preserved` applied to the stabilized diagrams: they are symmetric,
transitive, and preserved by arrows on lists bounded at both levels.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {n : ℕ} {L : Set (Finset (Fin n))}

/-- **The presentation clause** for the scheme of the first route over the geometric
pre-scheme, with the template of its term presentations. -/
theorem GLPreScheme.TermPresentations.scheme_presentations {P : GLPreScheme D n L}
    {bT : Cardinal.{u}} (Tp : P.TermPresentations bT) (b : Cardinal.{u}) (hbT : bT ≤ b)
    (hcat : ∀ μ ∈ P.eligible, GLCategoricalAt D n L μ)
    (hdown : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible)
      (X : P.Object μ hμ) (ι : Type u)
      (occ : ι → Occurrence K (glShape n) (P.asSystem hμ X)),
      b ≤ ν → ν ≤ μ → #ι ≤ ν →
      ∃ Y : P.Object ν hν, ∃ f : SystemArrow K (glShape n) (P.asSystem hν Y) (P.asSystem hμ X),
        P.permitted Y X f ∧ ∀ i, ∃ y : Occurrence K (glShape n) (P.asSystem hν Y),
          occ i = ⟨y.1, f.onVertex y.1 y.2⟩)
    (hrev : ∀ σ : Cardinal.{u}, ∃ b' : Cardinal.{u}, ∀ {μ : Cardinal.{u}}
      (hμ : μ ∈ P.eligible), b' ≤ μ → ∀ (X Y : P.Object μ hμ)
        (f : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y)),
        P.permitted X Y f →
        ∀ (ι : Type u) (xs : ι → Occurrence K (glShape n) (P.asSystem hμ X)), #ι ≤ σ →
          ∃ g : SystemArrow K (glShape n) (P.asSystem hμ Y) (P.asSystem hμ X),
            P.permitted Y X g ∧
            ∀ i, g.onVertex (xs i).1 (f.onVertex (xs i).1 (xs i).2) = (xs i).2)
    (horb : ∀ α : Type u, ∃ b' B : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible),
      b' ≤ μ → ∀ {ι : Type u} (Z : ι → P.Object μ hμ)
        (zs : ∀ i, α → Occurrence K (glShape n) (P.asSystem hμ (Z i))),
        (∀ i j, i ≠ j →
          ¬ ∃ f : SystemArrow K (glShape n) (P.asSystem hμ (Z i)) (P.asSystem hμ (Z j)),
            P.permitted (Z i) (Z j) f ∧
            ∀ a, zs j a = ⟨(zs i a).1, f.onVertex (zs i a).1 (zs i a).2⟩) →
        #ι ≤ B)
    (hloc : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), b ≤ μ → ∀ (X Y : P.Object μ hμ)
      (F : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y)),
      (∀ s : Finset (Occurrence K (glShape n) (P.asSystem hμ X)),
        ∃ (κ : Cardinal.{u}) (hκ : κ ∈ P.eligible) (_ : b ≤ κ) (X' Y' : P.Object κ hκ)
          (i : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hμ X))
          (j : SystemArrow K (glShape n) (P.asSystem hκ Y') (P.asSystem hμ Y))
          (h : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hκ Y')),
          P.permitted X' X i ∧ P.permitted Y' Y j ∧ P.permitted X' Y' h ∧
          ∀ o ∈ s, ∃ o' : Occurrence K (glShape n) (P.asSystem hκ X'),
            i.occImage o' = o ∧ j.occImage (h.occImage o') = F.occImage o) →
      P.permitted X Y F)
    (E : (P.routeScheme b hcat hdown hrev horb hloc).Receiving) :
    HasTermPresentations (E.scheme Tp.template) := by
  have hEl : E.R ⊆ P.eligible := fun μ hμ => (E.sub hμ).1
  have hElb : ∀ μ ∈ E.R, bT ≤ μ := fun μ hμ => hbT.trans (E.sub hμ).2
  exact
    { finiteSupport := ⟨Tp.fs⟩
      present := ⟨Tp.fs,
        fun {μ} hμ I _ _ _ hI => Tp.pres (hEl hμ) (hElb μ hμ) I hI,
        fun {μ} hμ I _ _ _ hI v => Tp.e (hEl hμ) (hElb μ hμ) I hI v,
        fun {μ} hμ I _ _ _ hI {i j} h x => Tp.e_edge (hEl hμ) (hElb μ hμ) I hI h x,
        fun {μ ν} hμ hν I J _ _ _ _ _ _ hI hJ f =>
          Tp.arrow (hEl hμ) (hEl hν) (hElb μ hμ) (hElb ν hν) I J hI hJ f,
        fun {μ} hμ X => Tp.onto (hEl hμ) (hElb μ hμ) X,
        fun {μ ν} hμ hν I J _ _ _ _ _ _ hI hJ {α} hαμ hαν v t U hU ρ =>
          Tp.natural_of_preserved E.R hEl hElb
            (fun {α μ ν} hμ hν X Y xs ys => E.DEq hμ hν X Y xs ys)
            (fun {α μ ν} hμ hν X Y xs ys h => RouteScheme.Receiving.DEq.symm E h)
            (fun {α μ ν κ} hμ hν hκ X Y Z xs ys zs h₁ h₂ =>
              RouteScheme.Receiving.DEq.trans E h₁ h₂)
            (fun {α μ ν} hμ hν X Y f hf xs hαμ hαν =>
              RouteScheme.Receiving.DEq.of_arrow E hμ hν f hf xs hαμ hαν)
            hμ hν I J hI hJ hαμ hαν v t U hU ρ⟩ }

end
end AEC
