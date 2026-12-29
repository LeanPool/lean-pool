/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Potential
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxyPath
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ShapeNormLeMeanPassage
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PotentialIntegrableAuxBasic

/-!
# The potential at the origin is integrable

Source: Part V, Section 3.1 (proof of Lemma 3.1, integrability). With `R = |z|₁` and `h ≤ μ ≤ g`,
`μ(z) ≥ c₀ R`, the summand `(λ_n h(z) - T(0,z))₊` is positive only on the lower-deviation event
`T < g(z) - C R^{7/8}` of `proxy_path` once `R` is large for this `n`, because `(1 - λ_n) c₀ R = c₀
R / (2 n²)`
beats `C R^{7/8}`. On this event the summand is at most `‖h‖ R`, so its expectation is at most
`‖h‖ R · C e^{-c R^{1/4}}`, which is summable over `ℤ²`; the finitely many nearer summands have the
deterministic bound
`‖h‖ R`. The supremum is bounded by the sum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.PotentialIntegrableAux

/-- The potential at the origin has finite mean. -/
theorem lintegral_potential_zero_lt_top
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (h : Plane →L[ℝ] ℝ) (hdom : ∀ x, h x ≤ μ.val x) (n : ℕ+) :
    ∫⁻ ω, potential h n ω 0 ∂P < ∞ := by
  classical
  obtain ⟨K₀, -, C, c, hC, hc, htail, -⟩ := proxy_path P F hPF p hp hMoment hAtom μ hμ
  obtain ⟨c₀, hc₀, hlow⟩ := lower_l1_le μ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
  have hn2 : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = c₀ / (2 * (n : ℝ) ^ 2) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; positivity
  obtain ⟨R₀, hR₀⟩ := exists_rpow_le (C := C) hκ
  obtain ⟨R₁, hR₁def⟩ : ∃ R₁ : ℕ, R₁ = max R₀ 1 := ⟨_, rfl⟩
  have hlam : tilt n = 1 - 1 / (2 * (n : ℝ) ^ 2) := rfl
  have hlam0 : 0 ≤ tilt n := by
    rw [hlam]
    have : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one hn2]; nlinarith
    linarith
  have hlam1 : tilt n ≤ 1 := by
    rw [hlam]
    have : 0 ≤ 1 / (2 * (n : ℝ) ^ 2) := by positivity
    linarith
  have hKnn : 0 ≤ ‖h‖ := norm_nonneg h
  have hμg : ∀ z : ℤ × ℤ, μ.val (toPlane z) ≤ (meanPassage P z).toReal := fun z =>
    shapeNorm_le_meanPassage P F hPF p hp hMoment hAtom μ hμ z
  -- the summands
  let term : ℤ × ℤ → Config → ℝ≥0∞ := fun z ω =>
    ENNReal.ofReal (tilt n * h (toPlane z) - (passageTime ω 0 z : ℝ))
  have hmeas : ∀ z, Measurable (term z) := fun z =>
    ENNReal.measurable_ofReal.comp (measurable_const.sub (Shape.measurable_passageTime_real 0 z))
  have hpot : ∀ ω, potential h n ω 0 ≤ ∑' z, term z ω := fun ω => by
    unfold potential
    refine iSup_le fun z => ?_
    simp only [toPlane_zero, sub_zero]
    exact le_tsum (f := fun z => term z ω) z
  -- a crude bound on the summand
  have hcrude : ∀ (z : ℤ × ℤ) (ω : Config),
      tilt n * h (toPlane z) - (passageTime ω 0 z : ℝ) ≤ ‖h‖ * (l1 z : ℝ) := by
    intro z ω
    have h1 := abs_apply_toPlane_le h z
    have h2 : tilt n * h (toPlane z) ≤ |h (toPlane z)| := by
      calc tilt n * h (toPlane z) ≤ tilt n * |h (toPlane z)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hlam0
        _ ≤ 1 * |h (toPlane z)| := mul_le_mul_of_nonneg_right hlam1 (abs_nonneg _)
        _ = |h (toPlane z)| := one_mul _
    have h3 : (0 : ℝ) ≤ (passageTime ω 0 z : ℝ) := NNReal.coe_nonneg _
    linarith
  -- the lower-deviation event
  have hevent : ∀ (z : ℤ × ℤ), R₀ ≤ l1 z → ∀ ω : Config,
      0 < tilt n * h (toPlane z) - (passageTime ω 0 z : ℝ) →
      (passageTime ω 0 z : ℝ) < (meanPassage P z).toReal - C * ((l1 z : ℕ) : ℝ) ^ (7 / 8 : ℝ) := by
    intro z hz ω hpos
    have h1 : tilt n * h (toPlane z) ≤ tilt n * μ.val (toPlane z) :=
      mul_le_mul_of_nonneg_left (hdom _) hlam0
    have h2 : κ * (l1 z : ℝ) ≤ (1 / (2 * (n : ℝ) ^ 2)) * μ.val (toPlane z) := by
      calc κ * (l1 z : ℝ) = (1 / (2 * (n : ℝ) ^ 2)) * (c₀ * (l1 z : ℝ)) := by
            rw [hκdef]; field_simp
        _ ≤ (1 / (2 * (n : ℝ) ^ 2)) * μ.val (toPlane z) :=
            mul_le_mul_of_nonneg_left (hlow z) (by positivity)
    have h3 : tilt n * μ.val (toPlane z) =
        μ.val (toPlane z) - (1 / (2 * (n : ℝ) ^ 2)) * μ.val (toPlane z) := by
      rw [hlam]; ring
    have h4 := hR₀ (l1 z) hz
    have h5 := hμg z
    linarith
  -- the bound for each summand
  let b : ℤ × ℤ → ℝ≥0∞ := fun z =>
    (if l1 z < R₁ then ENNReal.ofReal (‖h‖ * (R₁ : ℝ)) else 0) +
      ENNReal.ofReal (‖h‖ * C * ((l1 z : ℝ) * Real.exp (-(c * (l1 z : ℝ) ^ (1 / 4 : ℝ)))))
  have hterm : ∀ z, ∫⁻ ω, term z ω ∂P ≤ b z := by
    intro z
    by_cases hz : l1 z < R₁
    · have hle : ∫⁻ ω, term z ω ∂P ≤ ENNReal.ofReal (‖h‖ * (R₁ : ℝ)) := by
        calc ∫⁻ ω, term z ω ∂P ≤ ∫⁻ _ω, ENNReal.ofReal (‖h‖ * (R₁ : ℝ)) ∂P := by
              refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
              refine (hcrude z ω).trans ?_
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz.le) hKnn
          _ = ENNReal.ofReal (‖h‖ * (R₁ : ℝ)) := by simp
      simp only [b, hz, ↓reduceIte]
      exact hle.trans le_self_add
    · have hz' : R₀ ≤ l1 z := by omega
      have hz1 : 1 ≤ l1 z := by omega
      set E : Set Config := {ω | (passageTime ω 0 z : ℝ) <
        (meanPassage P z).toReal - C * ((l1 z : ℕ) : ℝ) ^ (7 / 8 : ℝ)} with hE
      have hPE : P E ≤ ENNReal.ofReal (C * Real.exp (-(c * ((l1 z : ℕ) : ℝ) ^ (1 / 4 : ℝ)))) :=
        (htail (l1 z) hz1 z rfl).2.2.2
      have hpt : ∀ ω, term z ω ≤ E.indicator (fun _ => ENNReal.ofReal (‖h‖ * (l1 z : ℝ))) ω := by
        intro ω
        by_cases hω : ω ∈ E
        · rw [indicator_of_mem hω]
          exact ENNReal.ofReal_le_ofReal (hcrude z ω)
        · rw [indicator_of_notMem hω]
          refine le_of_eq (ENNReal.ofReal_eq_zero.2 ?_)
          by_contra hcon
          exact hω (hevent z hz' ω (not_le.1 hcon))
      calc ∫⁻ ω, term z ω ∂P
          ≤ ∫⁻ ω, E.indicator (fun _ => ENNReal.ofReal (‖h‖ * (l1 z : ℝ))) ω ∂P :=
            lintegral_mono hpt
        _ ≤ ENNReal.ofReal (‖h‖ * (l1 z : ℝ)) * P E := lintegral_indicator_const_le _ _
        _ ≤ ENNReal.ofReal (‖h‖ * (l1 z : ℝ)) *
              ENNReal.ofReal (C * Real.exp (-(c * ((l1 z : ℕ) : ℝ) ^ (1 / 4 : ℝ)))) :=
            by gcongr
        _ = ENNReal.ofReal (‖h‖ * C *
              ((l1 z : ℝ) * Real.exp (-(c * (l1 z : ℝ) ^ (1 / 4 : ℝ))))) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hKnn (Nat.cast_nonneg _))]
            congr 1
            ring
        _ ≤ b z := by
            simp only [b, hz, ↓reduceIte]
            exact le_add_self
  -- summing
  have hfirst : ∑' z : ℤ × ℤ, (if l1 z < R₁ then ENNReal.ofReal (‖h‖ * (R₁ : ℝ)) else 0) < ⊤ := by
    rw [tsum_eq_sum (s := (Finset.Icc (-(R₁ : ℤ)) R₁) ×ˢ (Finset.Icc (-(R₁ : ℤ)) R₁))]
    · refine ENNReal.sum_lt_top.2 fun z _ => ?_
      split_ifs
      · exact ENNReal.ofReal_lt_top
      · exact ENNReal.zero_lt_top
    · intro z hz
      refine ite_eq_right_iff.2 fun hlt => ?_
      exfalso
      apply hz
      simp only [Finset.mem_product, Finset.mem_Icc]
      unfold l1 at hlt
      omega
  have hsecond : ∑' z : ℤ × ℤ, ENNReal.ofReal
      (‖h‖ * C * ((l1 z : ℝ) * Real.exp (-(c * (l1 z : ℝ) ^ (1 / 4 : ℝ))))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by positivity)
      ((summable_l1_mul_exp hc).mul_left (‖h‖ * C))]
    exact ENNReal.ofReal_lt_top
  calc ∫⁻ ω, potential h n ω 0 ∂P ≤ ∫⁻ ω, ∑' z, term z ω ∂P := lintegral_mono hpot
    _ = ∑' z, ∫⁻ ω, term z ω ∂P := lintegral_tsum fun z => (hmeas z).aemeasurable
    _ ≤ ∑' z, b z := tsum_le_tsum hterm
    _ = (∑' z : ℤ × ℤ, (if l1 z < R₁ then ENNReal.ofReal (‖h‖ * (R₁ : ℝ)) else 0)) +
          ∑' z : ℤ × ℤ, ENNReal.ofReal
            (‖h‖ * C * ((l1 z : ℝ) * Real.exp (-(c * (l1 z : ℝ) ^ (1 / 4 : ℝ))))) :=
        tsum_add
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hfirst, hsecond⟩

end AhlbergHoffman.Strict.Improvement.PotentialIntegrableAux
