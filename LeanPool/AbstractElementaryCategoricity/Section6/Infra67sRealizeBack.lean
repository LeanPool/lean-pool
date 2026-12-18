/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage

/-!
- result: Corollary 6.7 (realization into a larger level), arbitrary working scheme, return step
- step: an amalgam at level `μ` of `A → B` (level `ν < μ`) and `A → N` yields an arrow `B → N` over
  `A`
- excerpt: eventual.pdf p.43 (proof of Corollary 6.7) "The placed tuple, all of A, and the
  previously assigned list together have cardinality at most ν, which is bounded at µ. Saturation
  at µ therefore realizes their whole joint diagram back in the actual N, fixing the existing
  parameters."
- note: Interpretation (proof route), not a repair: the paper's saturation step is applied once, to
  the whole of `B` together with all of `A` (cardinality at most `ν`, bounded at `µ`), inside a
  level-`µ` amalgam `Z` of `B` and `N` over `A` (the stub `infra_67s_amalgam_at_mu`, the paper's
  "compact placement in a chart of N"); "Mixed preservation and an isomorphism of µ-objects
  implementing the matching enumeration" then gives the arrow: the realization in `N` is matched
  with the copy in `Z` by a structural isomorphism `Z ≅ N` (`diagram_iso`), and `B → Z → N` is a
  composite of permitted arrows.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Corollary 6.7, return step (any scheme).** If `ν < μ` are eligible levels, `f : A → B` is an
arrow of level-`ν` objects, `i : A → N` an arrow into a level-`μ` object, and `k : B → Z`,
`c : N → Z` are permitted arrows into a level-`μ` object with `f ≫ k = i ≫ c`, then there is a
permitted `g : B → N` with `f ≫ g = i`. Proof (eventual.pdf p.43 "Saturation at µ therefore
realizes their whole joint diagram back in the actual N, fixing the existing parameters"):
saturation at `µ` realizes the joint diagram of `A` and `B` in `Z` over the image of `A` in `N`;
a structural isomorphism `Z ≅ N` matches the two enumerations, and `g = k ≫ θ`. -/
theorem infra_67s_realize_back {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} (hνμ : ν < μ)
    {A B : W.Object ν hν} {N Z : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hν B))
    (i : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ N))
    (k : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ Z))
    (c : SystemArrow K S (W.asSystem hμ N) (W.asSystem hμ Z))
    (hk : W.permitted (X := B) (Y := Z) k) (hc : W.permitted (X := N) (Y := Z) c)
    (hcomm : f.comp k = i.comp c) :
    ∃ g : SystemArrow K S (W.asSystem hν B) (W.asSystem hμ N),
      W.permitted (X := B) (Y := N) g ∧ f.comp g = i := by
  classical
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  let α := Occurrence K S (W.asSystem hν A)
  let β := Occurrence K S (W.asSystem hν B)
  have hα : #α < μ := (General.cardOcc A).trans_lt hνμ
  have hβ : #β < μ := (General.cardOcc B).trans_lt hνμ
  have hsum : #(α ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0 hα hβ
  let xs : α → Occurrence K S (W.asSystem hμ N) := fun a => i.mapOcc a
  let base : α → Occurrence K S (W.asSystem hμ Z) := fun a => c.mapOcc (i.mapOcc a)
  let ext : α ⊕ β → Occurrence K S (W.asSystem hμ Z) := Sum.elim base (fun b => k.mapOcc b)
  have hdiag : W.DiagramEq (X := N) (Y := Z) xs base := W.diagram_preserved N Z c hc xs hα hα
  -- "Saturation at µ therefore realizes their whole joint diagram back in the actual N, fixing the
  -- existing parameters": the joint diagram of `A` and `B` in `Z`, realized in `N` over `i(A)`.
  obtain ⟨Z', h, zs, hh, hzs1, hzs2⟩ :=
    hW.2.2.1.saturated N Z xs base ext hα hβ (fun _ => rfl) hdiag
  have hd1 := W.diagram_preserved N Z' h hh xs hα hα
  obtain ⟨φ, hφ, hφx⟩ := (W.diagram_iso N Z' xs _ hα).1 hd1
  have hbij := W.isStructIso_bijective N Z' φ hφ
  choose x hx using fun j : α ⊕ β => (hbij (zs j).1).2 (zs j).2
  let zs' : α ⊕ β → Occurrence K S (W.asSystem hμ N) := fun j => ⟨(zs j).1, x j⟩
  have hzs'1 : ∀ a, zs' (Sum.inl a) = xs a := by
    have key : ∀ (a : Occurrence K S (W.asSystem hμ Z'))
        (y : ((W.asSystem hμ N).obj a.1).carrier) (b : Occurrence K S (W.asSystem hμ N)),
        a = ⟨b.1, φ.onVertex b.1 b.2⟩ → φ.onVertex a.1 y = a.2 →
          (⟨a.1, y⟩ : Occurrence K S (W.asSystem hμ N)) = b := by
      rintro ⟨v, a2⟩ y ⟨v', b2⟩ he hy
      simp only [Sigma.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have he' := eq_of_heq he
      subst he'
      exact congrArg (Sigma.mk v) ((hbij v).1 hy)
    intro a
    exact key (zs (Sum.inl a)) (x (Sum.inl a)) (xs a) ((hzs1 a).trans (hφx a)) (hx _)
  have h6 : W.DiagramEq (X := N) (Y := Z') zs' zs :=
    (W.diagram_iso N Z' zs' zs hsum).2 ⟨φ, hφ, fun j => Sigma.ext rfl (heq_of_eq (hx j).symm)⟩
  have hNZ : W.DiagramEq (X := N) (Y := Z) zs' ext := W.diagram_trans N Z' Z zs' zs ext h6 hzs2
  -- "an isomorphism of µ-objects implementing the matching enumeration"
  obtain ⟨θ, hθ, hθx⟩ :=
    (W.diagram_iso Z N ext zs' hsum).1 (W.diagram_symm N Z zs' ext hNZ)
  refine ⟨k.comp θ, W.comp k θ hk (W.structural_iso Z N θ hθ), ?_⟩
  apply SystemArrow.ext
  intro v
  apply Language.Embedding.ext
  intro y
  have hkf : k.onVertex v (f.onVertex v y) = c.onVertex v (i.onVertex v y) := by
    have := congrArg (fun F : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ Z) =>
      F.onVertex v y) hcomm
    simpa [SystemArrow.comp] using this
  have hsig : (⟨v, θ.onVertex v (c.onVertex v (i.onVertex v y))⟩ :
      Occurrence K S (W.asSystem hμ N)) = ⟨v, i.onVertex v y⟩ :=
    (hθx (Sum.inl ⟨v, y⟩)).symm.trans (hzs'1 ⟨v, y⟩)
  have hval := eq_of_heq (Sigma.mk.inj hsig).2
  change θ.onVertex v (k.onVertex v (f.onVertex v y)) = i.onVertex v y
  rw [hkf]
  exact hval

end
end AEC
