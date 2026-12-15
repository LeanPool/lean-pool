/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianSignedSpatialWeight
public import LeanPool.C187.C187FeynmanKacTaylor

/-! Uniform real L² exponential moments for the compact Taylor argument. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace C187.PassB

variable {L : ℕ}
local notation "Cfg" => KatoConfiguration L
local notation "Path" => BrownianConfigurationPaths L
local notation "μP" => configBrownianMeasure L

theorem uniform_realL2_abs_pairAction_exponential {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (q T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Cfg,
      let F := fun ω => Real.exp (q * ‖continuousConfigBrownianAction a T (pairPotential w) ω‖)
      MemLp F 2 μP ∧ C187.realL2Size μP F ≤ C := by
  obtain ⟨c₁, h₁⟩ := exists_integral_exp_two_pairExponent_bound (L := L) hw hKato q T hT
  obtain ⟨c₂, h₂⟩ := exists_integral_exp_two_pairExponent_bound (L := L) hw hKato (-q) T hT
  refine ⟨Real.sqrt (c₁ + c₂), Real.sqrt_nonneg _, fun a => ?_⟩
  let A := continuousConfigBrownianAction a T (pairPotential w)
  let F (ω : Path) := Real.exp (q * ‖A ω‖)
  let U (ω : Path) := Real.exp (2 * brownianPairExponent w q T a ω)
  let V (ω : Path) := Real.exp (2 * brownianPairExponent w (-q) T a ω)
  have hA : Measurable A := measurable_brownian_action_at (measurable_pairPotential hw) a T
  have hF : Measurable F := (hA.norm.const_mul q).exp
  have hI : Integrable (fun ω => U ω + V ω) μP := (h₁ a).1.add (h₂ a).1
  have hPoint (ω : Path) : F ω ^ 2 ≤ U ω + V ω := by
    change Real.exp (q * ‖A ω‖) ^ 2 ≤
      Real.exp (2 * (-q * A ω)) + Real.exp (2 * (-(-q) * A ω))
    rw [pow_two, ← Real.exp_add, Real.norm_eq_abs]
    rcases le_total 0 (A ω) with h | h
    · rw [abs_of_nonneg h]
      have he : q * A ω + q * A ω = 2 * (-(-q) * A ω) := by ring
      rw [he]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [abs_of_nonpos h]
      have he : q * (-A ω) + q * (-A ω) = 2 * (-q * A ω) := by ring
      rw [he]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hSq : Integrable (fun ω => F ω ^ 2) μP :=
    hI.mono_nonneg (hF.pow_const (2 : ℕ)).aestronglyMeasurable
      (ae_of_all μP fun _ => sq_nonneg _) (ae_of_all μP hPoint)
  refine ⟨(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 hSq, ?_⟩
  apply Real.sqrt_le_sqrt
  change (∫ ω, ‖F ω‖ ^ 2 ∂μP) ≤ c₁ + c₂
  have hFn (ω : Path) : ‖F ω‖ = F ω := Real.norm_of_nonneg (Real.exp_pos _).le
  simp only [hFn]
  calc
    _ ≤ ∫ ω, U ω + V ω ∂μP := integral_mono hSq hI hPoint
    _ = (∫ ω, U ω ∂μP) + ∫ ω, V ω ∂μP := integral_add (h₁ a).1 (h₂ a).1
    _ ≤ _ := add_le_add (h₁ a).2 (h₂ a).2

end C187.PassB
