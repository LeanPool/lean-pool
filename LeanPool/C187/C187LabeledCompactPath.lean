/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianL2SpatialContinuity
public import LeanPool.C187.C187BrownianTerminalLinear
public import LeanPool.C187.C187FeynmanKacTaylor

/-! The continuous literal path action as an operator with a compact target. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace C187.PassB

variable {L : ℕ} {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "Cfg" => KatoConfiguration L
local notation "Path" => BrownianConfigurationPaths L
local notation "State" => Lp ℝ 2 (volume : Measure Cfg)
local notation "μP" => configBrownianMeasure L

/-- Evaluate the native real L² path action on any continuously included compact set. -/
theorem exists_labeled_compact_heat_family (x : K → Cfg) (hx : Continuous x)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U : Cfg → ℝ} (hU : Continuous U) (hU₀ : ∀ a, 0 ≤ U a)
    (T : ℝ) (hT : 0 < T) :
    ∃ S : ℝ → State →L[ℝ] C(K, ℝ), ∀ g u k,
      S g u k = continuousConfigBrownianFeynmanKacValue (x k) T
        (fun a => U a + g * pairPotential w a) u := by
  have hEach (g : ℝ) : ∃ P : State →L[ℝ] C(K, ℝ), ∀ u k,
      P u k = continuousConfigBrownianFeynmanKacValue (x k) T
        (fun a => U a + g * pairPotential w a) u := by
    let V (a : Cfg) := U a + g * pairPotential w a
    have hV : Measurable V := hU.measurable.add ((measurable_pairPotential hw).const_mul g)
    obtain ⟨_, _, hW⟩ := continuousConfigBrownianFeynmanKac_sqMoment hw hKato hU hU₀ g
    have hWt (a : Cfg) : (∫⁻ ω, ENNReal.ofReal
        (Real.exp (-continuousConfigBrownianAction a T V ω) ^ 2) ∂μP) ≠ ∞ :=
      ((hW T hT.le a).trans_lt ENNReal.ofReal_lt_top).ne
    obtain ⟨B, hB, hNorm⟩ := exists_uniform_brownianL2_bound hw hKato hU hU₀ g T hT
    let P (u : State) : C(K, ℝ) :=
      ⟨fun k => continuousConfigBrownianFeynmanKacValue (x k) T V u,
        (continuous_uncut_feynmanKac_realL2 hw hKato hU hU₀ g T hT u).comp hx⟩
    let Q : State →ₗ[ℝ] C(K, ℝ) := {
      toFun := P
      map_add' := fun u v => by
        apply ContinuousMap.ext
        intro k
        change continuousConfigBrownianFeynmanKacValue (x k) T V (⇑(u + v)) =
          continuousConfigBrownianFeynmanKacValue (x k) T V u +
            continuousConfigBrownianFeynmanKacValue (x k) T V v
        exact (continuousConfigBrownianFeynmanKacValue_congr_ae_terminal hT (x k) V
          (Lp.coeFn_add u v)).trans
            (continuousConfigBrownianFeynmanKacValue_add_terminal hT (x k)
              hV (Lp.memLp u) (Lp.memLp v) (hWt (x k)))
      map_smul' := fun c u => by
        apply ContinuousMap.ext
        intro k
        change continuousConfigBrownianFeynmanKacValue (x k) T V (⇑(c • u)) =
          c * continuousConfigBrownianFeynmanKacValue (x k) T V u
        exact (continuousConfigBrownianFeynmanKacValue_congr_ae_terminal hT (x k) V
          (Lp.coeFn_smul c u)).trans
            (continuousConfigBrownianFeynmanKacValue_smul_terminal (x k) T V u c) }
    refine ⟨Q.mkContinuous B (fun u => ?_), fun _ _ => rfl⟩
    apply (ContinuousMap.norm_le (Q u) (mul_nonneg hB (norm_nonneg u))).2
    exact fun k => hNorm u (x k)
  choose S hS using hEach
  exact ⟨S, hS⟩

end C187.PassB
