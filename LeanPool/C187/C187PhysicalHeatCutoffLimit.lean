/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CFCCompactBridge
public import LeanPool.C187.C187BrownianCutoffPairLimit
public import LeanPool.C187.C187PhysicalCutoffPathSign

/-! The two sides of the physical heat formula have the same cutoff limit. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ}
local notation "Cfg" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "State" => ConfigurationL2 N M

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue realCutoffHeatPair in
/-- Given the matching fixed-cutoff operators and strong physical resolvent
limit, their literal scalar Brownian limits are the native compact heat. -/
theorem physical_heat_pair_of_strong_cutoff_limit {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ωx ωy g s : ℝ) {F ψ : Z → ℝ} (hF : Measurable F)
    {m : ℝ} (hFmax : ∀ a, ‖F a‖ ≤ m) (hψ : Integrable ψ)
    (f k : State) (t : ℝ≥0) (ht : 0 < (t : ℝ))
    (R : ℕ → State →L[ℝ] State) (T : State →L[ℝ] State)
    (hR : ∀ n, (R n).IsPositive) (hT : T.IsPositive) (hTc : IsCompactOperator T)
    {C : ℝ} (hRC : ∀ n, ‖R n‖ ≤ C) (hTC : ‖T‖ ≤ C)
    (hLimit : ∀ v : State, Tendsto (fun n => R n v) atTop (𝓝 (T v)))
    (hPair : ∀ n, (∫ a : Z, ψ a * continuousConfigBrownianFeynmanKacValue a t
        (pathPhysicalCutoff N M ωx ωy g w n) F) =
      realCutoffHeatPair (X := Cfg) (μ := (volume : Measure Cfg)) (R n) s f k t) :
    (∫ a : Z, ψ a * continuousConfigBrownianFeynmanKacValue a t
        (fun x => boundedCutoffPathTrap (N + M) ωx ωy x + g * pairPotential w x) F) =
      ⟪compactResolventHeat T hTc hT.isSymmetric s t f, k⟫_ℝ := by
  let U := boundedCutoffPathTrap (N + M) ωx ωy
  let P (n : ℕ) := ∫ a : Z, ψ a * continuousConfigBrownianFeynmanKacValue a t
    (pathPhysicalCutoff N M ωx ωy g w n) F
  let Q (n : ℕ) := realCutoffHeatPair (X := Cfg) (μ := (volume : Measure Cfg)) (R n) s f k t
  have hP := tendsto_continuousConfigBrownianFeynmanKacValue_cutoff_pair (L := N + M)
    (U := U) (F := F) (ψ := ψ) hw hKato (continuous_boundedCutoffPathTrap _ _ _)
    (boundedCutoffPathTrap_nonneg _ _ _) hF hFmax hψ g t ht.le
  have hH := tendsto_realCutoffHeatPair_of_strong (X := Cfg) (μ := (volume : Measure Cfg))
    hR hT hRC hTC hLimit s f k ht
  have he : P =ᶠ[atTop] Q := Eventually.of_forall hPair
  have hQ := hH.congr' he.symm
  exact (tendsto_nhds_unique hP hQ).trans
    (realCutoffHeatPair_eq_compactResolventHeat T hTc hT.isSymmetric s t ht f k)

end C187.PassB
