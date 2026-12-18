/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Lemma 10.1 (Preservation of nonalgebraicity)
- source: source/openai-tex/build/sections/10-geometry.tex:23-25
- step: "Its value is then the value of equality with an element of A. Every such equality has
  value false for p, whereas equality with its alleged realization c has value true."
- Equality between two entries of a bounded list is part of its diagram: equal diagrams of
  bounded lists agree on which entries coincide (Definition 5.2(3): homogeneity `diagram_iso`
  at one level, the mixed downward clause to reach one level).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Equal diagrams of lists bounded at both levels agree on equalities of entries. -/
theorem infra_10_1_diag_eq_transfer {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : HasMixedDownward W)
    {α : Type u} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    (X : W.Object μ hμ) (Y : W.Object ν hν)
    (xs : α → Occurrence K S (W.asSystem hμ X)) (ys : α → Occurrence K S (W.asSystem hν Y))
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (hαμ : #α < μ) (hαν : #α < ν) (a b : α) :
    xs a = xs b ↔ ys a = ys b := by
  classical
  -- one-level case: `μ ≤ ν`; drop `ys` to level `μ` and use homogeneity there
  have key : ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
      (X : W.Object μ hμ) (Y : W.Object ν hν)
      (xs : α → Occurrence K S (W.asSystem hμ X)) (ys : α → Occurrence K S (W.asSystem hν Y)),
      W.DiagramEq (X := X) (Y := Y) xs ys → #α < μ → #α < ν → μ ≤ ν →
      (xs a = xs b ↔ ys a = ys b) := by
    intro μ ν hμ hν X Y xs ys h hαμ hαν hle
    obtain ⟨Y', g, hg, hys⟩ := hW.downward hν hμ Y α ys hle hαμ.le
    choose ys' hys' using hys
    have hpush : W.DiagramEq (X := Y') (Y := Y) ys' ys := by
      have := W.diagram_preserved Y' Y g hg ys' hαμ hαν
      have heq : (fun i => (⟨(ys' i).1, g.onVertex (ys' i).1 (ys' i).2⟩ :
          Occurrence K S (W.asSystem hν Y))) = ys := funext fun i => (hys' i).symm
      rwa [heq] at this
    have hxy' : W.DiagramEq (X := X) (Y := Y') xs ys' :=
      W.diagram_trans X Y Y' xs ys ys' h (W.diagram_symm Y' Y ys' ys hpush)
    obtain ⟨φ, hφ, hφys⟩ := (W.diagram_iso X Y' xs ys' hαμ).mp hxy'
    have hbij := W.isStructIso_bijective X Y' φ hφ
    have occ_inj : ∀ {X₁ X₂ : SystemObject K S} (k : SystemArrow K S X₁ X₂)
        (o o' : Occurrence K S X₁),
        (⟨o.1, k.onVertex o.1 o.2⟩ : Occurrence K S X₂) = ⟨o'.1, k.onVertex o'.1 o'.2⟩ →
        o = o' := by
      intro X₁ X₂ k o o' hoo
      obtain ⟨v, x⟩ := o
      obtain ⟨v', x'⟩ := o'
      simp only [Sigma.mk.injEq] at hoo
      obtain ⟨rfl, hx⟩ := hoo
      have := (k.onVertex v).injective (eq_of_heq hx)
      subst this; rfl
    constructor
    · intro hab
      rw [hys' a, hys' b, hφys a, hφys b, hab]
    · intro hab
      rw [hys' a, hys' b] at hab
      have h1 := occ_inj g _ _ hab
      rw [hφys a, hφys b] at h1
      exact occ_inj φ _ _ h1
  rcases le_total μ ν with hle | hle
  · exact key X Y xs ys h hαμ hαν hle
  · exact (key Y X ys xs (W.diagram_symm X Y xs ys h) hαν hαμ hle).symm

end
end AEC
