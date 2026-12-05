/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalHeatPairTypes

/-! The exact spatial testing interface on the common native cutoff family. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace C187.PassB

variable {N M : ℕ} {ωx ωy g s : ℝ}
local notation "Cfg" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "G₀" => oscillatorHilbertGraph N M 0 0
local notation "J₀" => oscillatorHilbertState N M 0 0
local notation "State" => ConfigurationL2 N M
local notation "Bilin₀" => G₀ →L[ℝ] G₀ →L[ℝ] ℝ

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue
    realCutoffHeatPair oscillatorHilbertState in
theorem native_fixed_heat_pair_at {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z) (n : ℕ)
    {C : Bilin₀} (hC : @jointCutoffGraphPair N M ωx ωy g w s n C)
    (hSym : ∀ x y, C x y = C y x) (hLower : ∀ x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ C x x)
    (S : State →L[ℝ] G₀) (hS : ∀ f y, C (S f) y = ⟪f, J₀ y⟫_ℝ)
    {F ψ : Z → ℝ} (hF : Continuous F) {m : ℝ} (hBound : ∀ a, |F a| ≤ m)
    (hF₁ : Integrable F) (hψ : Integrable ψ)
    (hSign : SeparatelyAntisymmetric (fun x : Cfg => F (labeledPositions x)))
    (f k : State) (hf : (f : Cfg → ℝ) =ᵐ[volume] fun x => F (labeledPositions x))
    (hk : (k : Cfg → ℝ) =ᵐ[volume] fun x => ψ (labeledPositions x))
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    (∫ a : Z, ψ a * continuousConfigBrownianFeynmanKacValue a t
      (pathPhysicalCutoff N M ωx ωy g w n) F) =
    realCutoffHeatPair (X := Cfg) (μ := (volume : Measure Cfg)) ((J₀).comp S) s f k t :=
  @boundedPhysicalCutoff_nativeTimeIdentity N M w hw heven ωx ωy g s n F ψ hF m hBound
    hF₁ hψ hSign f k hf hk C ⟨1 / 4, by norm_num, hLower⟩ hSym hC S hS t ht

end C187.PassB
