/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Minimal
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Transport

/-!
- result: Proposition 10.2 (A minimal type)
- source: source/openai-tex/build/sections/10-geometry.tex:31-37
- step: There is a sufficiently closed single-model level $ λ_{0}, a $ model $ M_{0} ∈ K $ of size
  $ λ_{0}, $ and a nonalgebraic singleton type $ p_{0} $ over $ M_{0} $ such that, over every $
  M_{0} ≤_{K} A ∈ K $ of size $ λ_{0}, $ there is exactly one nonalgebraic extension of $ p_{0}. $
- excerpt: There is a sufficiently closed single-model level $ λ_{0}, a $ model $ M_{0} ∈ K $ of
  size $ λ_{0}, $ and a nonalgebraic singleton type $ p_{0} $ over $ M_{0} $ such that, over every
  $ M_{0} ≤_{K} A ∈ K $ of size $ λ_{0}, $ there is exactly one nonalgebraic extension of $ p_{0}.
  $ This extension is its free lift.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The splitting construction: some nonalgebraic type over `M₀` has exactly one nonalgebraic
extension to every model of size `λ₀`, and that extension is realized by a fresh element. -/
theorem infra_10_2_type (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam0 : Cardinal.{u}} (hlam0 : LamClosedLevel K lam0) {M0 : Model K.τ} (hM : K.Mem M0)
    (hcard : Model.card M0 = lam0) :
    ∃ realizes : (M : Model K.τ) → Language.Embedding K.τ M0.carrier M.carrier → M.carrier → Prop,
      (∀ a : M0.carrier, ¬ realizes M0 (Language.Embedding.refl K.τ M0.carrier) a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier),
        K.Mem A → K.Strong f → Model.card A = lam0 →
        ∃ (N : Model K.τ) (g : Language.Embedding K.τ A.carrier N.carrier) (a : N.carrier),
          K.Mem N ∧ K.Strong g ∧ Model.card N = lam0 ∧ realizes N (g.comp f) a ∧ ∀ b, g b ≠ a) ∧
      (∀ (A : Model K.τ) (f : Language.Embedding K.τ M0.carrier A.carrier)
        (N1 N2 : Model K.τ)
        (g1 : Language.Embedding K.τ A.carrier N1.carrier)
        (g2 : Language.Embedding K.τ A.carrier N2.carrier)
        (a1 : N1.carrier) (a2 : N2.carrier),
        K.Mem A → K.Strong f → Model.card A = lam0 →
        K.Mem N1 → K.Mem N2 → Model.card N1 = lam0 → Model.card N2 = lam0 →
        K.Strong g1 → K.Strong g2 →
        realizes N1 (g1.comp f) a1 → realizes N2 (g2.comp f) a2 →
        (∀ b, g1 b ≠ a1) → (∀ b, g2 b ≠ a2) →
        ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
          (h2 : Language.Embedding K.τ N2.carrier N.carrier),
          K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ h1 a1 = h2 a2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
      (∀ (M N : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier)
        (g : Language.Embedding K.τ M.carrier N.carrier) (a : M.carrier),
        K.Mem M → K.Mem N → K.Strong f → K.Strong g →
        (realizes M f a ↔ realizes N (g.comp f) (g a))) ∧
      (∀ (M : Model K.τ) (f : Language.Embedding K.τ M0.carrier M.carrier) (a : M.carrier),
        realizes M f a →
        ∃ (S : Model K.τ) (s : Language.Embedding K.τ S.carrier M.carrier)
          (fS : Language.Embedding K.τ M0.carrier S.carrier) (b : S.carrier),
          K.Mem S ∧ K.Strong s ∧ K.Strong fS ∧ Model.card S = lam0 ∧ (∀ m, s (fS m) = f m) ∧
          s b = a ∧ realizes S fS b) := by
  obtain ⟨As, ps, hAs, hAsc, hmin⟩ := infra_10_2_minimal K hlam0 hM hcard
  exact infra_10_2_transport K hlam0 hAs hAsc ps hmin hM hcard

end
end AEC
