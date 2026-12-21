/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sPair
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sRenameIso
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sMixed76

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- source: source/openai-tex/build/sections/07-isolation.tex:4-5
- excerpt: "Let λ be a sufficiently closed eligible level, let X be an object there, and let
  p = tp(b/X) be a finite-tuple type. For every infinite θ < λ there is a same-level extension
  X ≤ U containing a realization of p such that tp(b, c/X) is isolated relative to b for every
  c ∈ U with |c| ≤ θ. More generally the assertion holds for a bounded mark b satisfying
  Definition 7.7, with |b| ≤ θ."
- note: general-scheme version of `proposition_7_8` (single-model, `AEC/Section7/Results.lean`);
  "sufficiently closed" is an eligible subclass of the Convention 5.3 class `T5`, as for
  `general_theorem_7_9_scheme`.
- interpretation (not a repair, Dec 8): `p` is a type over `X` at `X`'s level (`p.ν = μ`). Section 7
  preamble (aec.tex 2802): "All objects and extensions in a displayed type are at one eligible
  level,
  unless a change of level is stated." The one caller (`infra_79s_lift_isolate`) applies it to a
  same-level tuple (`asTuple`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 7.8 (arbitrary working scheme).** -/
theorem general_proposition_7_8_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ) (p : TupleOver K S W hμ X)
        (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.SatisfiesContinuityTied Cl p)) → p.ν = μ →
        ∃ (U : W.Object μ hμ)
          (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ U))
          (hf : W.permitted (X := X) (Y := U) f)
          (b : p.idx → Occurrence K S (W.asSystem hμ U)),
          SameGaloisType p (asTuple f hf b) (Equiv.refl _) (Equiv.refl _) ∧
          ∀ {J : Type u} (c : J → Occurrence K S (W.asSystem hμ U)), #J ≤ θ →
            IsRelativelyIsolated (uIdx := p.idx) (cIdx := J)
              (asTuple f hf (seqJoint b c)) (Equiv.refl (p.idx ⊕ J)) := by
  obtain ⟨T6, h6, H6⟩ := infra_79s_mixed_76 W hW T5 hT5
  obtain ⟨T1, h1, H1⟩ := infra_78s_pair W hW T5 hT5 Cl
  refine ⟨T1 ∩ T6, h1.inter h6, ?_⟩
  rintro μ ⟨m1, m6⟩ hμ X p θ hθ hθμ hp hpν
  obtain ⟨κ, hκ, k6, hμκ, A, U, Xi, Yi, φ, hφ, incl, hincl, fa, hfa, fu, j, hj, b, -, hgal, hall⟩ :=
    H1 T6 h6 μ m1 hμ X p θ hθ hθμ hp hpν
  refine ⟨U, SystemArrow.comp φ incl, W.comp φ incl (W.structural_iso X A φ hφ) hincl, b, hgal, ?_⟩
  intro J c hJ
  obtain ⟨hg, ht, hiso⟩ := hall c hJ
  have hpθ : #p.idx ≤ θ := by
    rcases hp with hfin | ⟨hle, -⟩
    · exact (Cardinal.lt_aleph0_of_finite p.idx).le.trans hθ
    · exact hle
  have hsz : #(p.idx ⊕ J) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact ((add_le_add hpθ hJ).trans (Cardinal.add_eq_self hθ).le).trans_lt hθμ
  have h76 := H6 μ κ m6 k6 hμ hκ hμκ fa hfa (asTuple incl hincl (seqJoint b c))
    (asTuple j hj (fu.mapOcc ∘ seqJoint b c)) (Equiv.refl _) (Equiv.refl (p.idx ⊕ J)) rfl rfl
    hsz hg ht hiso
  exact infra_78s_rename_iso hW φ hφ incl hincl _ h76

end
end AEC
