/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalGroundPath
public import LeanPool.C187.C187BrownianL2SpatialContinuity

/-! A physical eigenstate with the exact Eq. (9) readback has a bounded,
continuous representative by one positive-time smoothing step. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology NNReal

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "State" => ConfigurationL2 N M

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue in
/-- If the native heat readback of a state is a positive scalar multiple of that
state, the physical Brownian L² bound gives an everywhere bounded representative. -/
theorem exists_bounded_continuous_rep_of_physical_heat_eigenstate
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (u : State) {c : ℝ} (hc : 0 < c) (t : ℝ≥0) (ht : 0 < (t : ℝ))
    (g : ℝ)
    (hRead :
      let P : X → ℝ := fun x => continuousConfigBrownianFeynmanKacValue (labeledPositions x)
        t (fun a => boundedCutoffPathTrap (N + M) ωx ωy a + g * pairPotential w a)
        (physicalLabeledL2 N M u)
      Continuous P ∧ P =ᵐ[volume] (c • u : State)) :
    ∃ (φ : X → ℝ) (B : ℝ), 0 ≤ B ∧ Continuous φ ∧
      (u : X → ℝ) =ᵐ[volume] φ ∧ ∀ y, |φ y| ≤ B := by
  let P : X → ℝ := fun x => continuousConfigBrownianFeynmanKacValue (labeledPositions x)
    t (fun a : Z => boundedCutoffPathTrap (N + M) ωx ωy a + g * pairPotential w a)
    (physicalLabeledL2 N M u)
  obtain ⟨C, hC, hPnorm⟩ := @exists_uniform_brownianL2_bound (N + M) w hw hKato
    (boundedCutoffPathTrap (N + M) ωx ωy)
    (continuous_boundedCutoffPathTrap (N + M) ωx ωy)
    (boundedCutoffPathTrap_nonneg (N + M) ωx ωy) g t ht
  let φ (x : X) := c⁻¹ * P x
  refine ⟨φ, c⁻¹ * (C * ‖physicalLabeledL2 N M u‖), by positivity,
    continuous_const.mul hRead.1, ?_, ?_⟩
  · filter_upwards [hRead.2, Lp.coeFn_smul c u] with x hx hcx
    change u x = c⁻¹ * P x
    rw [show P x = c * u x from hx.trans hcx, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · intro y
    dsimp only [φ]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hc.le), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hPnorm (physicalLabeledL2 N M u) (labeledPositions y))
      (inv_nonneg.mpr hc.le)

end C187.PassB
