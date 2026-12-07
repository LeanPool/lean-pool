/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteSelectedStates
public import LeanPool.FiniteStateNormality.Agafonov.KamaeWeissSource

/-!
# Kamae Weiss Theorem
-/

@[expose] public section

namespace Agafonov

/-- Kamae–Weiss preservation for every uniform finite base. Only the selected
residual classes must be finite; properness is retained as an explicit hypothesis. -/
theorem kamae_weiss_uniform {b : ℕ} (hb : 2 ≤ b) (S : List (Fin b) → Prop)
    (hS : FiniteSelectedResiduals S) {x y : ℕ → Fin b} (hx : IsNormal x)
    (hp : ProperOutput (languageSelector S) x) (hy : (languageSelector S).Produces x y) :
    IsNormal y := by
  exact (residualSelector S).normal_output_of_finite_keep hb
    ((finiteSelectedResiduals_iff_finite_keep_states S).mp hS) hx
    ((residualSelector_properOutput_iff S x).mpr hp)
    ((residualSelector_produces_iff S x y).mpr hy)

/-- The general binary Kamae–Weiss theorem with no finiteness assumption on
nonselecting residual states and no bounded-gap hypothesis. -/
theorem kamae_weiss : KamaeWeissTheorem := by
  intro S hS x y hx hp hy
  exact kamae_weiss_uniform (by decide) S hS hx hp hy

/-- The exact 1975 source formulation: finite selected quotient and finite ENNReal
upper limit of the one-based selected-position ratios. -/
theorem kamae_weiss_source : KamaeWeissSourceTheorem :=
  kamaeWeissTheorem_iff_source.mp kamae_weiss

/-- Every proper output of a finite-selected-residual rule exists uniquely and is normal. -/
theorem existsUnique_normal_kamae_weiss_output {b : ℕ} (hb : 2 ≤ b)
    (S : List (Fin b) → Prop) (hS : FiniteSelectedResiduals S) {x : ℕ → Fin b}
    (hx : IsNormal x) (hp : ProperOutput (languageSelector S) x) :
    ∃! y : ℕ → Fin b, (languageSelector S).Produces x y ∧ IsNormal y := by
  obtain ⟨y, hy⟩ := hp.infiniteOutput.exists_produces
  refine ⟨y, ⟨hy, kamae_weiss_uniform hb S hS hx hp hy⟩, ?_⟩
  intro z hz
  exact hz.1.unique hy hp.infiniteOutput

end Agafonov
