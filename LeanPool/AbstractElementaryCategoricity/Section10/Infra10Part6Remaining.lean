/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6Scheme
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6UniqueAmalg
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PB

/-!
# Proposition 10.6

The pointed working scheme, then the free-lift family `pᴮ` on that scheme.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Assemble the fixed-diagram working scheme and its nonalgebraic free-lift family. -/
theorem infra_10_6_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) :
    ∃ W : WorkingScheme K oneVertexShape.{u}, IsWorkingPackage W ∧
      (∀ μ ∈ W.eligible, D.lam0 < μ) ∧
      (∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ)) ∧
      -- Convention 5.3 (aec.tex 2130): the sufficiently closed levels contain an eligible subclass
      (∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ),
        ∃ P : PointedModel K D, P.M = (W.asSystem hμ X).obj PUnit.unit) ∧
      (∀ μ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ),
        ∃ f : SystemArrow K oneVertexShape (W.asSystem hμ X) (W.asSystem hμ Y),
          W.IsStructIso (X := X) (Y := Y) f) ∧
      ∃ C : PointedCopies D W, C.IsPointedScheme ∧
      (∀ (B : PointedModel K D), C.RealizesDiagram B →
        (∃ μ, μ ∈ W.eligible ∧ Model.card B.M = μ) →
        ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
          (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (a1 : N1.carrier)
          (a2 : N2.carrier),
          K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M → Model.card N2 = Model.card B.M →
          K.Strong g1 → K.Strong g2 →
          D.realizes N1 (g1.comp B.copy) a1 → D.realizes N2 (g2.comp B.copy) a2 →
          (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
          ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
            (h2 : Language.Embedding K.τ N2.carrier N.carrier),
            K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
        -- existence of `p^B` over each pointed object
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ),
          ∃ q : TupleOver K oneVertexShape.{u} W hμ B,
            q.ν = μ ∧ Nonempty (q.idx ≃ PUnit.{u + 1}) ∧ q.NonAlg ∧ q.ExtendsP0 D C) ∧
        -- uniqueness of the nonalgebraic extension of `p₀` over the whole base
        (∀ μ (hμ : μ ∈ W.eligible) (B : W.Object μ hμ)
          (q₁ q₂ : TupleOver K oneVertexShape.{u} W hμ B) (e : q₁.idx ≃ q₂.idx),
          Nonempty (q₁.idx ≃ PUnit.{u + 1}) → q₁.ν = μ → q₂.ν = μ →
          q₁.NonAlg → q₂.NonAlg → q₁.ExtendsP0 D C → q₂.ExtendsP0 D C →
          SameGaloisType q₁ q₂ e (Equiv.refl q₂.idx)) ∧
        -- the family lifts freely along pointed arrows, including permitted mixed arrows
        (∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
          (B : W.Object μ hμ) (B' : W.Object ν hν)
          (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
          (_hf : W.permitted (X := B) (Y := B') f)
          (q : TupleOver K oneVertexShape.{u} W hμ B),
          Nonempty (q.idx ≃ PUnit.{u + 1}) → q.ν = μ → q.NonAlg → q.ExtendsP0 D C →
          ∃ (q' : TupleOver K oneVertexShape.{u} W hν B') (e : q.idx ≃ q'.idx),
            q'.ν = ν ∧ q'.NonAlg ∧ q'.ExtendsP0 D C ∧ General.IsTiedFreeMixed f q q' e ∧
            ∃ (r : TupleOver K oneVertexShape.{u} W hμ B) (er : r.idx ≃ q'.idx),
              TupleOver.SectionRestrictOf f q' r er ∧
                SameGaloisType q r (e.trans er.symm) (Equiv.refl r.idx)) := by
  obtain ⟨W, hW, hlev, hne, hT5, hpt, ⟨C, hPS⟩, hiso⟩ := infra_10_6_scheme K D hD hD0
  have hamalg := infra_10_6_unique_amalg K D hD hD0 W hW hlev hne C hPS
  exact ⟨W, hW, hlev, hne, hT5, hpt, hiso, C, hPS, hamalg,
    infra_10_6_pB K D hD hD0 W hW hlev hne C hPS⟩

end
end AEC
