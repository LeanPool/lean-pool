/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Group
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Lag

/-! The response to a constant test (pl:3049–3052). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- h:constant (pl:3049–3052): the lag difference is integrable and `𝓡(1) = (EΔ_d² − EΔ²)/(2d)`. -/
theorem responseFunctional_one_of_useful_of_inputs
    (h_layeredProfile_attain_moments_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
    UsefulLaw F → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
    IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      (∀ y : ℤ, ∀ᵐ ω ∂P, ∃ w : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y =
          (layeredTime (k ^ 19) 0 m ω y w : EReal) +
            ((-(respTilt μ k t x * ((w : ℝ) - y)) : ℝ) : EReal) ∧
          layeredTime (k ^ 19) 0 m ω y w ≠ ⊤) ∧
      (∀ y : ℤ, Measurable (layeredProfile (k ^ 19) m (respTilt μ k t x) · y)) ∧
      (∀ y₀ : ℤ, P.map (fun ω (y : ℤ) =>
          (layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y + y₀)).toReal) =
        P.map (fun ω (y : ℤ) => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal)) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ y : ℤ,
        Integrable (fun ω => |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r) P ∧
        ∫ ω, |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r ∂P ≤
          C * ((m : ℝ) * (k : ℝ) ^ 19) ^ r)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty → ∀ fA fB : ℤ → ℝ,
      let q := respTilt μ k t x
      let L := k ^ 19
      let d := respShift μ k t
      let Δ := fun ω => groupValue L m q IA fA 0 ω - groupValue L m q IB fB 0 ω
      let Δd := fun ω => groupValue L m q IA fA d ω - groupValue L m q IB fB 0 ω
      Integrable (fun c => (∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c)
        ∂P) -
          (∫ ω, min (groupValue L m q IA fA d ω) (groupValue L m q IB fB 0 ω + c) ∂P)) ∧
      Integrable (fun ω => Δ ω ^ 2) P ∧ Integrable (fun ω => Δd ω ^ 2) P ∧
      ∫ ω, Δd ω ∂P = ∫ ω, Δ ω ∂P ∧
      (∀ c : ℝ, 0 ≤ c →
        (∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
          (∫ ω, min (groupValue L m q IA fA d ω) (groupValue L m q IB fB 0 ω + c) ∂P) =
        ∫ ω, (max (Δd ω - c) 0 - max (Δ ω - c) 0) ∂P) ∧
      (∀ c : ℝ, c < 0 →
        (∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
          (∫ ω, min (groupValue L m q IA fA d ω) (groupValue L m q IB fB 0 ω + c) ∂P) =
        ∫ ω, (max (c - Δd ω) 0 - max (c - Δ ω) 0) ∂P) ∧
      (1 ≤ d → responseFunctional P L m d q (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB (fun _ => 1) =
        ((∫ ω, Δd ω ^ 2 ∂P) - ∫ ω, Δ ω ^ 2 ∂P) / (2 * d)) := by
  obtain ⟨k₀, hwindow⟩ := h_layeredProfile_attain_moments_of_useful F hU P hP μ hμ
  refine ⟨k₀, ?_⟩
  intro k hk t ht m hm x hx IA IB hIA hIB fA fB
  let L := k ^ 19
  let q := respTilt μ k t x
  let d := respShift μ k t
  let A := groupValue L m q IA fA 0
  let A' := groupValue L m q IA fA d
  let B := groupValue L m q IB fB 0
  have hmA : Measurable A := measurable_groupValue L m q IA fA 0
  have hmA' : Measurable A' := measurable_groupValue L m q IA fA d
  have hmB : Measurable B := measurable_groupValue L m q IB fB 0
  obtain ⟨_, _, hmap, hmom⟩ := hwindow k hk t ht x hx m hm
  obtain ⟨_, _, hmoment⟩ := hmom 2 (by norm_num)
  have hy (y : ℤ) : Integrable (fun ω => (layeredProfile L m q ω y).toReal ^ 2) P := by
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs] using (hmoment
      y).1
  have hiA₂ : Integrable (fun ω => A ω ^ 2) P := crude_integrable_groupValue_sq hIA fA 0 hy
  have hiA'₂ : Integrable (fun ω => A' ω ^ 2) P := crude_integrable_groupValue_sq hIA fA d hy
  have hiB₂ : Integrable (fun ω => B ω ^ 2) P := crude_integrable_groupValue_sq hIB fB 0 hy
  have hfirst (X : Config 1 → ℝ) (hX : Measurable X)
      (hi : Integrable (fun ω => X ω ^ 2) P) : Integrable X P :=
    crude_integrable_of_rpow hX (r := 2) (by norm_num)
      (by simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs] using hi)
  have hiA := hfirst A hmA hiA₂
  have hiA' := hfirst A' hmA' hiA'₂
  have hiB := hfirst B hmB hiB₂
  have hΔ₂ := crude_integrable_sub_sq hmA hmB hiA₂ hiB₂
  have hΔ'₂ := crude_integrable_sub_sq hmA' hmB hiA'₂ hiB₂
  have hmean : ∫ ω, A' ω ∂P = ∫ ω, A ω ∂P :=
    crude_groupValue_mean_eq IA fA d (by simpa only [sub_eq_add_neg] using hmap (-(d : ℤ)))
  obtain ⟨hI, heq⟩ := crude_integral_lag hiA hiA' hiB hmean (hmA.sub hmB) (hmA'.sub hmB) hΔ₂ hΔ'₂
  refine ⟨hI, hΔ₂, hΔ'₂, ?_, ?_, ?_, ?_⟩
  · change (∫ ω, A' ω - B ω ∂P) = ∫ ω, A ω - B ω ∂P
    rw [integral_sub hiA' hiB, integral_sub hiA hiB, hmean]
  · intro c _
    exact (crude_lag_eq_ramps hiA hiA' hiB hmean c).1
  · intro c _
    exact (crude_lag_eq_ramps hiA hiA' hiB hmean c).2
  · intro _
    unfold responseFunctional
    simp only [one_mul]
    rw [heq]
    ring

end FPPCurvature
