/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalFixedHeatPairs
public import LeanPool.C187.C187NativeHeatOperatorBounds

/-! The literal positive-time identity at a fixed spatial test. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy g s : ℝ}
local notation "Cfg" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "G₀" => oscillatorHilbertGraph N M 0 0
local notation "J₀" => oscillatorHilbertState N M 0 0
local notation "State" => ConfigurationL2 N M
local notation "Bilin₀" => G₀ →L[ℝ] G₀ →L[ℝ] ℝ
local notation "Op" => State →L[ℝ] State

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue realCutoffHeatPair
    oscillatorHilbertState compactResolventHeat in
theorem native_uncut_heat_pair_at {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (C : ℕ → Bilin₀) (S : ℕ → State →L[ℝ] G₀)
    (hC : ∀ n, @jointCutoffGraphPair N M ωx ωy g w s n (C n))
    (hSym : ∀ n x y, C n x y = C n y x)
    (hLower : ∀ n x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ C n x x)
    (hS : ∀ n f y, C n (S n f) y = ⟪f, J₀ y⟫_ℝ)
    (T : Op) (hTp : T.IsPositive) (hTc : IsCompactOperator T) (hTn : ‖T‖ ≤ 4)
    (hStrong : ∀ f, Tendsto (fun n => J₀ (S n f)) atTop (𝓝 (T f)))
    {F ψ : Z → ℝ} (hF : Continuous F) {m : ℝ} (hBound : ∀ a, |F a| ≤ m)
    (hF₁ : Integrable F) (hψ : Integrable ψ)
    (hSign : SeparatelyAntisymmetric (fun x : Cfg => F (labeledPositions x)))
    (f k : State) (hf : (f : Cfg → ℝ) =ᵐ[volume] fun x => F (labeledPositions x))
    (hk : (k : Cfg → ℝ) =ᵐ[volume] fun x => ψ (labeledPositions x))
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    (∫ a : Z, ψ a * continuousConfigBrownianFeynmanKacValue a t
      (fun x => boundedCutoffPathTrap (N + M) ωx ωy x + g * pairPotential w x) F) =
    ⟪@compactResolventHeat State _ _ _ T hTc hTp.isSymmetric s t f, k⟫_ℝ :=
  let R (n : ℕ) : Op := (J₀).comp (S n)
  have hCc (n : ℕ) : IsCoercive (C n) := ⟨1 / 4, by norm_num, hLower n⟩
  have hPos (n : ℕ) :=
    @native_cutoff_ambient_positive N M (C n) (hCc n) (hSym n) (S n) (hS n)
  have hNorm (n : ℕ) :=
    @native_quarter_ambient_norm N M 0 0 (C n) (hLower n) (S n) (hS n)
  have hFmax (a : Z) : ‖F a‖ ≤ m := by simpa only [Real.norm_eq_abs] using hBound a
  have hPair (n : ℕ) := @native_fixed_heat_pair_at N M ωx ωy g s w hw heven n (C n) (hC n)
    (hSym n) (hLower n) (S n) (hS n) F ψ hF m hBound hF₁ hψ hSign f k hf hk t ht
  @physical_heat_pair_of_strong_cutoff_limit N M w hw hKato ωx ωy g s
    F ψ hF.measurable m hFmax hψ f k t ht R T hPos hTp hTc 4 hNorm hTn hStrong hPair

end C187.PassB
