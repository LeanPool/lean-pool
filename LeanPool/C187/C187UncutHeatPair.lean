/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalHeatAt

/-! The exact uncut Feynman–Kac identity in spatial pairings. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "State" => ConfigurationL2 N M
local notation "Op" => State →L[ℝ] State

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The scalar uncut comparison uses the full native weak inverse and
coincides with the checked Brownian cutoff limit. -/
theorem exists_physical_uncut_heat_pair {w : KatoPlane → ℝ}
    (hw : Measurable w) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hrel : PhysicalRelativePairBound N M w) (hx : 0 < ωx) (hy : 0 < ωy) (g : ℝ) :
    ∃ s > (0 : ℝ), ∃ (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
      (hPos : R.IsPositive) (hCompact : IsCompactOperator R),
      R = (J).comp T ∧ @trappedGraphPair N M ωx ωy g w s A ∧
        (∀ f y, A (T f) y = ⟪f, J y⟫_ℝ) ∧
        @PhysicalUncutHeatPair N M ωx ωy g w (@physicalCompactHeat N M R hPos hCompact s) := by
  have hInverses := @exists_strong_physicalCutoff_inverses N M ωx ωy w hw hrel g
  rcases hInverses with ⟨s, hs, C, S, A, T, hC, hCs, hCl, hS, hA, hAs, hAl, hT, hStrong⟩
  let R : Op := (J).comp T
  have hAc : IsCoercive A := ⟨1 / 4, by norm_num, hAl⟩
  have hTp : R.IsPositive := @native_oscillator_ambient_positive N M ωx ωy A hAc hAs T hT
  have hTc : IsCompactOperator R :=
    (isCompactOperator_oscillatorHilbertState (N := N) (M := M) hx hy).comp_clm T
  have hTn : ‖R‖ ≤ (4 : ℝ) :=
    @native_quarter_ambient_norm N M ωx ωy A hAl T hT
  refine ⟨s, hs, A, T, R, hTp, hTc, rfl, hA, hT, ?_⟩
  intro F ψ hF hBound hF₁ hψ hSign f k hf hk t ht
  rcases hBound with ⟨m, hBound⟩
  exact @native_uncut_heat_pair_at N M ωx ωy g s w hw heven hKato
    C S hC hCs hCl hS R hTp hTc hTn hStrong F ψ hF m hBound hF₁ hψ hSign f k hf hk t ht

end C187.PassB
