/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41InputUmegaki
public import LeanPool.C149.C149.PrescribedGraphEntropy
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

/-!
C149 / C003-B native DRE41 exact-input calibration at the literal finite-time
physical input family. It verifies uniform input residual, continuity, and
exact scale selection. No noisy-output transfer is claimed.
-/

@[expose] public section



noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE41.ExactInputCalibration
open C149.DRE41.InputUmegaki C149.DRE41.InputLog C149.DRE41.PhysicalWitness C003B.QuantumEntropy

variable {H J₀ J₁ : Type*}
variable [Fintype H] [DecidableEq H]
variable [Fintype J₀] [DecidableEq J₀]
variable [Fintype J₁] [DecidableEq J₁]

/-- Scale only the positive raw reference rates; the channel noise stays fixed. -/
def scaledRates {J : Type*} (h : ℝ) (γ : J → ℝ) : J → ℝ :=
  fun j => h * γ j

/-- Literal finite-time input divergence along the native (41.10) witness,
with the same T^-2 faithful comparison at every h. -/
def physicalInputCost (S τ C₀ : Matrix H H ℂ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (T h : ℝ) : ℝ :=
  quantumRelEntropy (comparisonState τ C₀ T)
    (physicalState S τ U₀ U₁ (scaledRates h γ₀) (scaledRates h γ₁) T)

/-- Raw, uncapped coefficient of the fixed comparison. -/
def rawInputCoefficient (τ C₀ : Matrix H H ℂ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) : ℝ :=
  inputCoefficient C₀ U₀ γ₀ + inputCoefficient (τ-C₀) U₁ γ₁

theorem scaledRates_pos {J : Type*} (γ : J → ℝ)
    (hγ : ∀ j, 0 < γ j) {h : ℝ} (hh : 0 < h) :
    ∀ j, 0 < scaledRates h γ j := fun j => mul_pos hh (hγ j)

/-- One time threshold controls every scale in a fixed compact bracket. -/
theorem exp_small_uniform {J : Type*} [Finite J] (γ : J → ℝ)
    (hγ : ∀ j, 0 < γ j) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop,
      ∀ h ∈ Set.Icc (1/2 : ℝ) (3/2), ∀ j,
        Real.exp (-T * scaledRates h γ j) ≤ b := by
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1
    (C149.DRE41.InputLog.eventually_exponential_small γ hγ hb)
  filter_upwards [eventually_ge_atTop (max 0 (2*s₀))] with T hT h hh j
  have hT0 : 0 ≤ T := (le_max_left 0 (2*s₀)).trans hT
  have hT2 : 2*s₀ ≤ T := (le_max_right 0 (2*s₀)).trans hT
  have hprod : T * (1/2 : ℝ) ≤ T*h := mul_le_mul_of_nonneg_left hh.1 hT0
  have hTh : s₀ ≤ T*h := by linarith
  have heq : -T * scaledRates h γ j = -(T*h) * γ j := by
    simp only [scaledRates]
    ring
  rw [heq]
  exact hs₀ (T*h) hTh j

omit [DecidableEq H] in
theorem inputCoefficient_scaled {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix H H ℂ) (U : Matrix H J ℂ) (γ : J → ℝ) (h : ℝ) :
    inputCoefficient B U (scaledRates h γ) = h * inputCoefficient B U γ := by
  simp only [inputCoefficient_eq_sum, scaledRates]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

omit [DecidableEq H] in
theorem inputCoefficient_regularized {J : Type*} [Fintype J] [DecidableEq J]
    (τ B : Matrix H H ℂ) (U : Matrix H J ℂ) (γ : J → ℝ) (η : ℝ) :
    inputCoefficient (regularizedBlock τ B η) U γ =
      (1-η)*inputCoefficient B U γ + (η/2)*inputCoefficient τ U γ := by
  unfold inputCoefficient regularizedBlock
  simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul,
    Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

omit [DecidableEq H] in
theorem regularizedCoefficient_twoBlocks (τ C₀ : Matrix H H ℂ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (η : ℝ) :
    inputCoefficient (regularizedBlock τ C₀ η) U₀ γ₀ +
      inputCoefficient (regularizedBlock τ (τ-C₀) η) U₁ γ₁ =
      rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁ +
      η * ((inputCoefficient τ U₀ γ₀ + inputCoefficient τ U₁ γ₁)/2 -
        rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁) := by
  rw [inputCoefficient_regularized, inputCoefficient_regularized]
  unfold rawInputCoefficient
  ring

theorem comparison_noise_scale_bound {T h : ℝ} (hT : 1 ≤ T)
    (hh : h ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    0 ≤ T*h*comparisonNoise T ∧ T*h*comparisonNoise T ≤ 3/2 := by
  have hTp : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hη : 0 ≤ comparisonNoise T := by unfold comparisonNoise; positivity
  have hTη : T*comparisonNoise T = 1/T := by
    unfold comparisonNoise
    field_simp
  have hTηle : T*comparisonNoise T ≤ 1 := by
    rw [hTη]
    exact (div_le_iff₀ hTp).2 (by simpa using hT)
  constructor
  · exact mul_nonneg (mul_nonneg hTp.le (by linarith [hh.1])) hη
  · calc
      T*h*comparisonNoise T = h*(T*comparisonNoise T) := by ring
      _ ≤ h*1 := mul_le_mul_of_nonneg_left hTηle (by linarith [hh.1])
      _ ≤ 3/2 := by simpa using hh.2

/-- Uniform quantitative cross-entropy estimate for one physical two-block reference. -/
theorem inputCrossEntropy_pointwise_bound {S τ B : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (T h : ℝ) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hd₀ : ∀ j, Real.exp (-T * scaledRates h γ₀ j) ≤ min 1 (m / 2))
    (hd₁ : ∀ j, Real.exp (-T * scaledRates h γ₁ j) ≤ min 1 (m / 2))
    (hB : B.PosSemidef) (hB' : (τ - B).PosSemidef) :
    |inputCrossEntropy S τ B U₀ U₁ (scaledRates h γ₀) (scaledRates h γ₁) T -
      T*h*(inputCoefficient B U₀ γ₀ + inputCoefficient (τ-B) U₁ γ₁)| ≤
      errorConstant m M := by
  have hcompat' : U₁ᴴ*τ*U₀ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hτ.isHermitian.eq, Matrix.conjTranspose_zero, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hcompat
  have h₀ := physicalReference_trace_bound (scaledRates h γ₀) (scaledRates h γ₁)
    T hm hM hS hSS hτ hU₀ hU₁ hcompat hfloor hceil
    (fun j => (hd₀ j).trans (min_le_left _ _))
    (fun j => (hd₁ j).trans (min_le_right _ _)) hB
  have h₁ := physicalReference_trace_bound (scaledRates h γ₁) (scaledRates h γ₀)
    T hm hM hS hSS hτ hU₁ hU₀ hcompat' hfloor hceil
    (fun j => (hd₁ j).trans (min_le_left _ _))
    (fun j => (hd₀ j).trans (min_le_right _ _)) hB'
  have hs := physicalReference_swap hS hSS hτ hU₀ hU₁
    (fun j => Real.exp (-T * scaledRates h γ₀ j))
    (fun j => Real.exp (-T * scaledRates h γ₁ j))
  rw [← hs] at h₁
  rw [inputCoefficient_scaled] at h₀
  rw [inputCoefficient_scaled] at h₁
  have hsum := abs_add_le
    (-(trace (B * CFC.log (physicalBlock S U₀ U₁
      (scaledRates h γ₀) (scaledRates h γ₁) T))).re -
      T*h*inputCoefficient B U₀ γ₀)
    (-(trace ((τ-B) * CFC.log (τ-physicalBlock S U₀ U₁
      (scaledRates h γ₀) (scaledRates h γ₁) T))).re -
      T*h*inputCoefficient (τ-B) U₁ γ₁)
  have htr : (trace B).re + (trace (τ-B)).re = 1 := by
    rw [trace_sub, Complex.sub_re]
    have := congrArg Complex.re htrace
    simp only [Complex.one_re] at this
    linarith
  have hbound : errorConstant m M * (trace B).re +
      errorConstant m M * (trace (τ-B)).re = errorConstant m M := by
    rw [← mul_add, htr, mul_one]
  calc
    _ = |(-(trace (B * CFC.log (physicalBlock S U₀ U₁
      (scaledRates h γ₀) (scaledRates h γ₁) T))).re -
      T*h*inputCoefficient B U₀ γ₀) +
      (-(trace ((τ-B) * CFC.log (τ-physicalBlock S U₀ U₁
      (scaledRates h γ₀) (scaledRates h γ₁) T))).re -
      T*h*inputCoefficient (τ-B) U₁ γ₁)| := by
        unfold inputCrossEntropy physicalBlock
        congr 1
        ring
    _ ≤ _ := hsum
    _ ≤ errorConstant m M * (trace B).re +
          errorConstant m M * (trace (τ-B)).re := by
      simpa only [physicalBlock, mul_assoc] using add_le_add h₀ h₁
    _ = errorConstant m M := hbound

/-- Actual two-block Umegaki cost differs from its moving comparison coefficient
by a constant independent of all scales inside the compact bracket. -/
theorem physicalInputCost_pointwise_bound {S τ C₀ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (T h : ℝ) {m M Kself : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ)
    (hη₀ : 0 < comparisonNoise T) (hη₁ : comparisonNoise T < 1)
    (hd₀ : ∀ j, Real.exp (-T * scaledRates h γ₀ j) ≤ min 1 (m / 2))
    (hd₁ : ∀ j, Real.exp (-T * scaledRates h γ₁ j) ≤ min 1 (m / 2))
    (hself : |(trace (comparisonState τ C₀ T *
      CFC.log (comparisonState τ C₀ T))).re| ≤ Kself) :
    |physicalInputCost S τ C₀ U₀ U₁ γ₀ γ₁ T h -
      T*h*(inputCoefficient (regularizedBlock τ C₀ (comparisonNoise T)) U₀ γ₀ +
        inputCoefficient (regularizedBlock τ (τ-C₀) (comparisonNoise T)) U₁ γ₁)| ≤
      Kself + errorConstant m M := by
  have hreg := faithfulComparisonRegularization hτ htrace hC₀.nonneg hC₁ hη₀ hη₁
  have hcompat' : U₁ᴴ*τ*U₀ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hτ.isHermitian.eq, Matrix.conjTranspose_zero, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hcompat
  have hA₀ : (physicalBlock S U₀ U₁ (scaledRates h γ₀) (scaledRates h γ₁) T).PosDef := by
    exact (physicalReference_log_bounds (scaledRates h γ₀) (scaledRates h γ₁)
      T hm hM hS hSS hτ hU₀ hU₁ hcompat hfloor hceil
      (fun j => (hd₀ j).trans (min_le_left _ _))
      (fun j => (hd₁ j).trans (min_le_right _ _))).1
  have hA₁ : (τ-physicalBlock S U₀ U₁ (scaledRates h γ₀) (scaledRates h γ₁) T).PosDef := by
    rw [physicalBlock, physicalReference_swap hS hSS hτ hU₀ hU₁]
    exact (physicalReference_log_bounds (scaledRates h γ₁) (scaledRates h γ₀)
      T hm hM hS hSS hτ hU₁ hU₀ hcompat' hfloor hceil
      (fun j => (hd₁ j).trans (min_le_left _ _))
      (fun j => (hd₀ j).trans (min_le_right _ _))).1
  have hcross : -(trace (comparisonState τ C₀ T *
      CFC.log (physicalState S τ U₀ U₁ (scaledRates h γ₀) (scaledRates h γ₁) T))).re =
      inputCrossEntropy S τ (regularizedBlock τ C₀ (comparisonNoise T)) U₀ U₁
        (scaledRates h γ₀) (scaledRates h γ₁) T := by
    unfold inputCrossEntropy
    rw [regularizedBlock_complement]
    have hh := block_crossEntropy hA₀.isHermitian hA₁.isHermitian
      (regularizedBlock τ C₀ (comparisonNoise T))
      (regularizedBlock τ (τ-C₀) (comparisonNoise T))
    change -(trace (comparisonState τ C₀ T *
      CFC.log (physicalState S τ U₀ U₁ (scaledRates h γ₀) (scaledRates h γ₁) T))).re = _ at hh
    exact hh.trans (by rfl)
  have hcrossBound := inputCrossEntropy_pointwise_bound γ₀ γ₁ T h hm hM hS hSS
    hτ htrace hU₀ hU₁ hcompat hfloor hceil hd₀ hd₁
    hreg.1.posSemidef (by rw [regularizedBlock_complement]; exact hreg.2.1.posSemidef)
  have hsum := abs_add_le
    (trace (comparisonState τ C₀ T * CFC.log (comparisonState τ C₀ T))).re
    (inputCrossEntropy S τ (regularizedBlock τ C₀ (comparisonNoise T)) U₀ U₁
      (scaledRates h γ₀) (scaledRates h γ₁) T -
      T*h*(inputCoefficient (regularizedBlock τ C₀ (comparisonNoise T)) U₀ γ₀ +
        inputCoefficient (regularizedBlock τ (τ-C₀) (comparisonNoise T)) U₁ γ₁))
  have hidentity : physicalInputCost S τ C₀ U₀ U₁ γ₀ γ₁ T h =
      (trace (comparisonState τ C₀ T * CFC.log (comparisonState τ C₀ T))).re +
      inputCrossEntropy S τ (regularizedBlock τ C₀ (comparisonNoise T)) U₀ U₁
        (scaledRates h γ₀) (scaledRates h γ₁) T := by
    unfold physicalInputCost
    change (trace (comparisonState τ C₀ T *
      (CFC.log (comparisonState τ C₀ T) -
        CFC.log (physicalState S τ U₀ U₁ (scaledRates h γ₀) (scaledRates h γ₁) T)))).re = _
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, ← hcross]
    ring
  rw [hidentity]
  calc
    _ = |(trace (comparisonState τ C₀ T * CFC.log (comparisonState τ C₀ T))).re +
      (inputCrossEntropy S τ (regularizedBlock τ C₀ (comparisonNoise T)) U₀ U₁
        (scaledRates h γ₀) (scaledRates h γ₁) T -
      T*h*(inputCoefficient (regularizedBlock τ C₀ (comparisonNoise T)) U₀ γ₀ +
        inputCoefficient (regularizedBlock τ (τ-C₀) (comparisonNoise T)) U₁ γ₁))| := by
      apply congrArg abs
      ring
    _ ≤ _ := hsum
    _ ≤ Kself + errorConstant m M := add_le_add hself (by
      simpa only [regularizedBlock_complement] using hcrossBound)

/-- The native literal physical input cost has a rate-scale-uniform O(1)
residual for all h in [1/2,3/2]. No output assertion is made. -/
theorem physicalInputCost_uniform_residual {τ C₀ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      ∀ h ∈ Set.Icc (1/2:ℝ) (3/2),
        |physicalInputCost (CFC.sqrt τ) τ C₀ U₀ U₁ γ₀ γ₁ T h -
          T*h*rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁| ≤ K := by
  obtain ⟨m,M,hm,hmM,hfloor,hceil⟩ :=
    C149.GraphEntropyExpansion.faithful_noise_bounds hτ
  have hM : 0 ≤ M := hm.le.trans hmM
  have hS : (CFC.sqrt τ).IsHermitian := (CFC.sqrt_nonneg τ).posSemidef.isHermitian
  have hSS : CFC.sqrt τ * CFC.sqrt τ = τ := by
    simpa only [pow_two] using CFC.sq_sqrt τ hτ.posSemidef.nonneg
  obtain ⟨Kself,hKself,hself⟩ := comparison_selfEntropy_bounded
    hτ.isHermitian hC₀.isHermitian
  let δ := (inputCoefficient τ U₀ γ₀ + inputCoefficient τ U₁ γ₁)/2 -
    rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁
  refine ⟨Kself + errorConstant m M + (3/2)*|δ|,
    add_nonneg (add_nonneg hKself (errorConstant_nonneg m M))
      (mul_nonneg (by norm_num) (abs_nonneg δ)), ?_⟩
  filter_upwards [comparisonNoise_eventually, hself,
    exp_small_uniform γ₀ hγ₀ (by positivity : 0 < min 1 (m / 2)),
    exp_small_uniform γ₁ hγ₁ (by positivity : 0 < min 1 (m / 2)),
    eventually_ge_atTop (1:ℝ)] with T hη hs hd₀ hd₁ hT h hh
  have hpoint := physicalInputCost_pointwise_bound γ₀ γ₁ T h hm hM hS hSS
    hτ htrace hU₀ hU₁ hcompat hfloor hceil hC₀ hC₁
    hη.1 hη.2 (hd₀ h hh) (hd₁ h hh) hs
  have hcoeff := regularizedCoefficient_twoBlocks τ C₀ U₀ U₁ γ₀ γ₁
    (comparisonNoise T)
  have hscale := comparison_noise_scale_bound hT hh
  have hδ : |T*h*comparisonNoise T*δ| ≤ (3/2)*|δ| := by
    rw [abs_mul, abs_of_nonneg hscale.1]
    exact mul_le_mul_of_nonneg_right hscale.2 (abs_nonneg δ)
  calc
    _ = |(physicalInputCost (CFC.sqrt τ) τ C₀ U₀ U₁ γ₀ γ₁ T h -
          T*h*(inputCoefficient (regularizedBlock τ C₀ (comparisonNoise T)) U₀ γ₀ +
            inputCoefficient (regularizedBlock τ (τ-C₀) (comparisonNoise T)) U₁ γ₁)) +
          T*h*comparisonNoise T*δ| := by
      apply congrArg abs
      rw [hcoeff]
      dsimp [δ]
      ring
    _ ≤ |physicalInputCost (CFC.sqrt τ) τ C₀ U₀ U₁ γ₀ γ₁ T h -
          T*h*(inputCoefficient (regularizedBlock τ C₀ (comparisonNoise T)) U₀ γ₀ +
            inputCoefficient (regularizedBlock τ (τ-C₀) (comparisonNoise T)) U₁ γ₁)| +
          |T*h*comparisonNoise T*δ| := abs_add_le _ _
    _ ≤ Kself + errorConstant m M + (3/2)*|δ| := add_le_add hpoint hδ

theorem continuous_physicalBlock_scale (S : Matrix H H ℂ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (T : ℝ) :
    Continuous (fun h : ℝ => physicalBlock S U₀ U₁
      (scaledRates h γ₀) (scaledRates h γ₁) T) := by
  unfold physicalBlock referenceEffect low high remainder projection
    C149.DRE41.PhysicalWitness.gram scaledRates
  fun_prop

theorem continuous_physicalState_scale (S τ : Matrix H H ℂ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (T : ℝ) :
    Continuous (fun h : ℝ => physicalState S τ U₀ U₁
      (scaledRates h γ₀) (scaledRates h γ₁) T) := by
  have hA := continuous_physicalBlock_scale S U₀ U₁ γ₀ γ₁ T
  simpa only [physicalState, blockState, Pi.sub_apply] using
    hA.matrix_fromBlocks continuous_const continuous_const (continuous_const.sub hA)

theorem physicalState_posDef_scaled {S τ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (T h : ℝ) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hd₀ : ∀ j, Real.exp (-T * scaledRates h γ₀ j) ≤ min 1 (m / 2))
    (hd₁ : ∀ j, Real.exp (-T * scaledRates h γ₁ j) ≤ min 1 (m / 2)) :
    (physicalState S τ U₀ U₁ (scaledRates h γ₀) (scaledRates h γ₁) T).PosDef := by
  have hcompat' : U₁ᴴ*τ*U₀ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hτ.isHermitian.eq, Matrix.conjTranspose_zero, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hcompat
  have hA₀ : (physicalBlock S U₀ U₁ (scaledRates h γ₀) (scaledRates h γ₁) T).PosDef := by
    exact (physicalReference_log_bounds (scaledRates h γ₀) (scaledRates h γ₁)
      T hm hM hS hSS hτ hU₀ hU₁ hcompat hfloor hceil
      (fun j => (hd₀ j).trans (min_le_left _ _))
      (fun j => (hd₁ j).trans (min_le_right _ _))).1
  have hA₁ : (τ-physicalBlock S U₀ U₁ (scaledRates h γ₀) (scaledRates h γ₁) T).PosDef := by
    rw [physicalBlock, physicalReference_swap hS hSS hτ hU₀ hU₁]
    exact (physicalReference_log_bounds (scaledRates h γ₁) (scaledRates h γ₀)
      T hm hM hS hSS hτ hU₁ hU₀ hcompat' hfloor hceil
      (fun j => (hd₁ j).trans (min_le_left _ _))
      (fun j => (hd₀ j).trans (min_le_right _ _))).1
  exact C149.PhysicalHS.reference_posDef hA₀ hA₁

theorem physicalState_faithful_scaled {S τ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (T h : ℝ) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hd₀ : ∀ j, Real.exp (-T * scaledRates h γ₀ j) ≤ min 1 (m / 2))
    (hd₁ : ∀ j, Real.exp (-T * scaledRates h γ₁ j) ≤ min 1 (m / 2)) :
    FaithfulWithMarginal
      (physicalState S τ U₀ U₁ (scaledRates h γ₀) (scaledRates h γ₁) T) τ := by
  refine ⟨physicalState_posDef_scaled γ₀ γ₁ T h hm hM hS hSS hτ
    hU₀ hU₁ hcompat hfloor hceil hd₀ hd₁, ?_, ?_⟩
  · rw [physicalState, trace_blockState, ← trace_add]
    simpa using htrace
  · rw [physicalState, helperMarginal_blockState]
    abel

/-- The literal finite-T input cost is continuous in the raw-rate scale on the
same bracket where the physical reference is uniformly faithful. -/
theorem physicalInputCost_continuousOn {τ C₀ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ) :
    ∀ᶠ T : ℝ in atTop,
      ContinuousOn
        (physicalInputCost (CFC.sqrt τ) τ C₀ U₀ U₁ γ₀ γ₁ T)
        (Set.Icc (1/2:ℝ) (3/2)) := by
  obtain ⟨m,M,hm,hmM,hfloor,hceil⟩ :=
    C149.GraphEntropyExpansion.faithful_noise_bounds hτ
  have hM : 0 ≤ M := hm.le.trans hmM
  have hS : (CFC.sqrt τ).IsHermitian := (CFC.sqrt_nonneg τ).posSemidef.isHermitian
  have hSS : CFC.sqrt τ * CFC.sqrt τ = τ := by
    simpa only [pow_two] using CFC.sq_sqrt τ hτ.posSemidef.nonneg
  filter_upwards [comparisonState_faithful_eventually hτ htrace hC₀ hC₁,
    exp_small_uniform γ₀ hγ₀ (by positivity : 0 < min 1 (m / 2)),
    exp_small_uniform γ₁ hγ₁ (by positivity : 0 < min 1 (m / 2))]
    with T hc hd₀ hd₁
  intro h hh
  have hphys (z : ℝ) (hz : z ∈ Set.Icc (1/2:ℝ) (3/2)) :=
    physicalState_posDef_scaled γ₀ γ₁ T z hm hM hS hSS hτ hU₀ hU₁
      hcompat hfloor hceil (hd₀ z hz) (hd₁ z hz)
  have hstate := continuous_physicalState_scale (CFC.sqrt τ) τ U₀ U₁ γ₀ γ₁ T
  have hlim : Tendsto
      (fun z : ℝ => physicalState (CFC.sqrt τ) τ U₀ U₁
        (scaledRates z γ₀) (scaledRates z γ₁) T)
      (𝓝[Set.Icc (1/2:ℝ) (3/2)] h)
      (𝓝 (physicalState (CFC.sqrt τ) τ U₀ U₁
        (scaledRates h γ₀) (scaledRates h γ₁) T)) :=
    hstate.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  unfold physicalInputCost
  apply C149.PrescribedGraphEntropy.tendsto_quantumRelEntropy
    tendsto_const_nhds hlim hc.1 (hphys h hh)
  · exact Filter.Eventually.of_forall (fun _ => hc.1)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact hphys z hz

theorem exists_exact_of_uniform_bracket
    (X : ℝ → ℝ) (T ξ K x : ℝ)
    (hbound : ∀ h ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), |X h - T * h * ξ| ≤ K)
    (hcont : ContinuousOn X (Set.Icc (1 / 2 : ℝ) (3 / 2)))
    (hlo : T * (1 / 2) * ξ + K ≤ x)
    (hhi : x ≤ T * (3 / 2) * ξ - K) :
    ∃ h ∈ Set.Icc (1/2:ℝ) (3/2), X h = x := by
  have hXlo : X (1/2) ≤ x := by
    have hh := (abs_le.mp (hbound (1/2) (by constructor <;> norm_num))).2
    linarith
  have hXhi : x ≤ X (3/2) := by
    have hh := (abs_le.mp (hbound (3/2) (by constructor <;> norm_num))).1
    linarith
  exact intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 3/2) hcont ⟨hXlo,hXhi⟩

/-- Uniform O(1) residual and finite-time continuity give exact target cost,
without a monotonicity assumption. -/
theorem eventually_exists_exact_scale
    (X : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (ξ : ℝ)
    (hξ : 0 < ξ)
    (hx : Tendsto (fun T : ℝ => x T / T) atTop (𝓝 ξ))
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      ∀ h ∈ Set.Icc (1/2:ℝ) (3/2), |X T h - T*h*ξ| ≤ K)
    (hcont : ∀ᶠ T : ℝ in atTop,
      ContinuousOn (X T) (Set.Icc (1/2:ℝ) (3/2))) :
    ∀ᶠ T : ℝ in atTop,
      ∃ h ∈ Set.Icc (1/2:ℝ) (3/2), X T h = x T := by
  obtain ⟨K,hK,hbound⟩ := hbound
  have hξlo : 3*ξ/4 < ξ := by linarith
  have hξhi : ξ < 5*ξ/4 := by linarith
  have hratio := hx.eventually (Ioo_mem_nhds hξlo hξhi)
  filter_upwards [hbound, hcont, hratio,
    eventually_ge_atTop (max 1 (4*K/ξ))] with T hb hc hr hT
  have hTp : 0 < T := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hT)
  have hTxi : 4*K ≤ T*ξ := by
    have := (div_le_iff₀ hξ).mp ((le_max_right _ _).trans hT)
    linarith
  have hxl := mul_lt_mul_of_pos_right hr.1 hTp
  have hxu := mul_lt_mul_of_pos_right hr.2 hTp
  have hprod : x T / T * T = x T := by field_simp
  rw [hprod] at hxl hxu
  have hlo : T*(1/2)*ξ + K ≤ x T := by nlinarith
  have hhi : x T ≤ T*(3/2)*ξ - K := by nlinarith
  exact exists_exact_of_uniform_bracket (X T) T ξ K (x T) hb hc hlo hhi

theorem tendsto_one_of_exact_scale
    (X : ℝ → ℝ → ℝ) (x h : ℝ → ℝ) (ξ K : ℝ)
    (hξ : 0 < ξ)
    (hx : Tendsto (fun T : ℝ => x T / T) atTop (𝓝 ξ))
    (hbound : ∀ᶠ T : ℝ in atTop,
      ∀ z ∈ Set.Icc (1/2:ℝ) (3/2), |X T z - T*z*ξ| ≤ K)
    (hexact : ∀ᶠ T : ℝ in atTop,
      h T ∈ Set.Icc (1/2:ℝ) (3/2) ∧ X T (h T) = x T) :
    Tendsto h atTop (𝓝 1) := by
  have hres : ∀ᶠ T : ℝ in atTop,
      |X T (h T) - T*h T*ξ| ≤ K := by
    filter_upwards [hbound,hexact] with T hb he
    exact hb (h T) he.1
  have hlow : ∀ᶠ T : ℝ in atTop,
      -K ≤ X T (h T) - T*h T*ξ :=
    hres.mono (fun _ hz => (abs_le.mp hz).1)
  have hupp : ∀ᶠ T : ℝ in atTop,
      X T (h T) - T*h T*ξ ≤ K :=
    hres.mono (fun _ hz => (abs_le.mp hz).2)
  have hzero : Tendsto (fun T : ℝ => (X T (h T)-T*h T*ξ)/T) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hlow hupp tendsto_id
  have hlim : Tendsto
      (fun T : ℝ => (x T/T - (X T (h T)-T*h T*ξ)/T)/ξ)
      atTop (𝓝 1) := by
    convert (hx.sub hzero).div_const ξ using 1
    simp [hξ.ne']
  apply hlim.congr'
  filter_upwards [hexact, eventually_gt_atTop (0:ℝ)] with T he hT
  have hTne : T ≠ 0 := ne_of_gt hT
  change (x T/T - (X T (h T)-T*h T*ξ)/T)/ξ = h T
  rw [he.2]
  field_simp
  ring

theorem exists_exact_scale_tendsto_one
    (X : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (ξ : ℝ)
    (hξ : 0 < ξ)
    (hx : Tendsto (fun T : ℝ => x T / T) atTop (𝓝 ξ))
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      ∀ z ∈ Set.Icc (1/2:ℝ) (3/2), |X T z - T*z*ξ| ≤ K)
    (hcont : ∀ᶠ T : ℝ in atTop,
      ContinuousOn (X T) (Set.Icc (1/2:ℝ) (3/2))) :
    ∃ h : ℝ → ℝ, Tendsto h atTop (𝓝 1) ∧
      ∀ᶠ T : ℝ in atTop,
        h T ∈ Set.Icc (1/2:ℝ) (3/2) ∧ X T (h T) = x T := by
  classical
  have hE := eventually_exists_exact_scale X x ξ hξ hx hbound hcont
  let h (T : ℝ) : ℝ :=
    if he : ∃ z ∈ Set.Icc (1/2:ℝ) (3/2), X T z = x T then
      Classical.choose he else 1
  have hexact : ∀ᶠ T : ℝ in atTop,
      h T ∈ Set.Icc (1/2:ℝ) (3/2) ∧ X T (h T) = x T := by
    filter_upwards [hE] with T he
    simpa only [h, dite_eq_left he] using Classical.choose_spec he
  obtain ⟨K,hK,hb⟩ := hbound
  exact ⟨h, tendsto_one_of_exact_scale X x h ξ K hξ hx hb hexact, hexact⟩

/-- Native DRE41 exact input calibration for a fixed literal physical witness.
The comparison noise is exactly T^-2, the prepared states/marginal are unchanged,
and all positive raw rates are scaled by h_T→1. This is an input theorem only. -/
theorem source_physical_exact_input_scale {τ C₀ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ)
    (x : ℝ → ℝ)
    (hξ : 0 < rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop
      (𝓝 (rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁))) :
    ∃ h : ℝ → ℝ, Tendsto h atTop (𝓝 1) ∧
      ∀ᶠ T : ℝ in atTop,
        h T ∈ Set.Icc (1/2:ℝ) (3/2) ∧
        physicalInputCost (CFC.sqrt τ) τ C₀ U₀ U₁ γ₀ γ₁ T (h T) = x T := by
  exact exists_exact_scale_tendsto_one
    (physicalInputCost (CFC.sqrt τ) τ C₀ U₀ U₁ γ₀ γ₁) x
    (rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁) hξ hx
    (physicalInputCost_uniform_residual γ₀ γ₁ hγ₀ hγ₁ hτ htrace
      hU₀ hU₁ hcompat hC₀ hC₁)
    (physicalInputCost_continuousOn γ₀ γ₁ hγ₀ hγ₁ hτ htrace
      hU₀ hU₁ hcompat hC₀ hC₁)

/-- Full finite-T physical input realization along the selected h_T: both
states are faithful normalized densities with exact helper marginal τ. -/
theorem source_physical_exact_input_faithful {τ C₀ : Matrix H H ℂ}
    {U₀ : Matrix H J₀ ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (hτ : τ.PosDef) (htrace : τ.trace = 1)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ)
    (x : ℝ → ℝ)
    (hξ : 0 < rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop
      (𝓝 (rawInputCoefficient τ C₀ U₀ U₁ γ₀ γ₁))) :
    ∃ h : ℝ → ℝ, Tendsto h atTop (𝓝 1) ∧
      ∀ᶠ T : ℝ in atTop,
        h T ∈ Set.Icc (1/2:ℝ) (3/2) ∧
        FaithfulWithMarginal (comparisonState τ C₀ T) τ ∧
        FaithfulWithMarginal (physicalState (CFC.sqrt τ) τ U₀ U₁
          (scaledRates (h T) γ₀) (scaledRates (h T) γ₁) T) τ ∧
        physicalInputCost (CFC.sqrt τ) τ C₀ U₀ U₁ γ₀ γ₁ T (h T) = x T := by
  obtain ⟨h,hlim,hexact⟩ := source_physical_exact_input_scale γ₀ γ₁ hγ₀ hγ₁
    hτ htrace hU₀ hU₁ hcompat hC₀ hC₁ x hξ hx
  obtain ⟨m,M,hm,hmM,hfloor,hceil⟩ :=
    C149.GraphEntropyExpansion.faithful_noise_bounds hτ
  have hM : 0 ≤ M := hm.le.trans hmM
  have hS : (CFC.sqrt τ).IsHermitian := (CFC.sqrt_nonneg τ).posSemidef.isHermitian
  have hSS : CFC.sqrt τ * CFC.sqrt τ = τ := by
    simpa only [pow_two] using CFC.sq_sqrt τ hτ.posSemidef.nonneg
  refine ⟨h,hlim,?_⟩
  filter_upwards [hexact, comparisonState_faithful_eventually hτ htrace hC₀ hC₁,
    exp_small_uniform γ₀ hγ₀ (by positivity : 0 < min 1 (m / 2)),
    exp_small_uniform γ₁ hγ₁ (by positivity : 0 < min 1 (m / 2))]
    with T he hc hd₀ hd₁
  exact ⟨he.1, hc, physicalState_faithful_scaled γ₀ γ₁ T (h T) hm hM
    hS hSS hτ htrace hU₀ hU₁ hcompat hfloor hceil
    (hd₀ (h T) he.1) (hd₁ (h T) he.1), he.2⟩


end C149.DRE41.ExactInputCalibration
