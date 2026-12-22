/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.SlopeTree
public import LeanPool.PlanarHalvingLines.SlopeTree.Lemma4_1Intervals

/-! # Geometric hypotheses of the slope tree -/

@[expose] public section

namespace Halving

open SlopeTree SlopeTreeGeom

theorem geomHyp_holds : ∃ (CA : ℝ → ℝ) (CI CL : ℝ → ℕ → ℝ),
    (∀ ξ b1, 0 ≤ CL ξ b1) ∧ GeomHyp (1 / dExp) CA CI CL := by
  refine ⟨CA_eq2_1, CI_lemma4_1, CL_lemma4_1, CL_lemma4_1_nonneg, ?_⟩
  intro N F hm θ hθ _ _ _
  obtain ⟨y', hy1, hy2⟩ := exists_perturb F
  refine ⟨actData F hm θ hθ, ?_, ?_⟩
  · intro ξ hξ b1 α β s₀ W hW hB
    exact lemma4_1itv F hy1 hy2 hξ b1 α β s₀ W hW hB
  · intro ξ hξ b1 α β s₀ τ' K J hτ hJ hd hb
    exact lemma4_1int F hy1 hy2 hξ b1 α β s₀ τ' K J hτ hJ hd hb

end Halving
