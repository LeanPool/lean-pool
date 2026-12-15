/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringExactBulkE6
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # C173 Native Spring Bulk Kernel Derivative -/

public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace C173.SpringBridge

/-- Differentiate the actual compact-square Rook/Shrikhande kernel
paired with the original stationary OU bridge displacements at a
fixed harmonic baseline. The bumps are held fixed as the spring
moves, and the exact E6 factor and Haar clock are retained. -/
theorem native_spring_fixed_bridge_bulk_derivative
    {α T κ τ a b c p q r : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    let ν := physicalSpringTimeSquare τ
    let h₁ := brightBridgeCovariance α T a b c
    let h₂ := brightBridgeCovariance α T p q r
    HasDerivAt
      (fun k => (18/(16 : ℝ) ^ 4) * ∫ z : ℝ × ℝ, h₁ z.1 ^ 2 * h₂ z.2 ^ 2*
        C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂ν)
      ((18/(16 : ℝ) ^ 4) * ∫ z : ℝ × ℝ, h₁ z.1 ^ 2 * h₂ z.2 ^ 2*
        deriv (C173.SpringProfile.twoTimeKernel α |z.1-z.2|) κ ∂ν)
      κ := by
  let S := Icc (κ/2) (κ + κ/2)
  let X := Icc (0 : ℝ) τ ×ˢ Icc (0 : ℝ) τ
  let ν := physicalSpringTimeSquare τ
  let _ : IsFiniteMeasure ν := by
    change IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict X)
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  let lag (z : ℝ × ℝ) := |z.1-z.2|
  let W (z : ℝ × ℝ) := (brightBridgeCovariance α T a b c z.1) ^ 2*
    (brightBridgeCovariance α T p q r z.2) ^ 2
  let F (k : ℝ) (z : ℝ × ℝ) := W z * C173.SpringProfile.twoTimeKernel α (lag z) k
  let rate (m : ℝ) (w : ℝ × (ℝ × ℝ)) := α + m * max w.1 (κ/2)
  let D (x d : ℝ) := (-(2 * α * ((x + α)/x)/x ^ 2)-2 * d * ((x + α)/x) ^ 2) * Real.exp (-2 * x * d)
  let G (w : ℝ × (ℝ × ℝ)) := W w.2*
    (6 * (D (rate 4 w) (lag w.2) * 4) + 9 * (D (rate 8 w) (lag w.2) * 8))
  have hS : S ∈ 𝓝 κ := Icc_mem_nhds (by linarith) (by linarith)
  have hκS : κ ∈ S := ⟨by linarith, by linarith⟩
  have hX : ∀ᵐ z ∂ν, z ∈ X := ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have lC : Continuous lag := (continuous_fst.sub continuous_snd).abs
  have wC : Continuous W :=
    (((bright_bridge_covariance_continuous α T a b c).comp continuous_fst).pow 2).mul
      (((bright_bridge_covariance_continuous α T p q r).comp continuous_snd).pow 2)
  have modeC (x : ℝ) : Continuous (fun z => C173.SpringProfile.darkMode α (lag z) x) := by
    unfold C173.SpringProfile.darkMode
    exact (Real.continuous_exp.comp (lC.const_mul (-2 * x))).const_mul (((x + α)/x) ^ 2)
  have fC (k : ℝ) : Continuous (F k) :=
    wC.mul (((modeC (α + 4 * k)).const_mul 6).add ((modeC (α + 8 * k)).const_mul 9))
  have dc (m : ℝ) (hm : 0 ≤ m) :
      Continuous (fun w : ℝ × (ℝ × ℝ) => D (rate m w) (lag w.2)) := by
    have rC : Continuous (rate m) := continuous_const.add (continuous_const.mul
      (continuous_fst.max continuous_const))
    have qC : Continuous (fun w : ℝ × (ℝ × ℝ) => lag w.2) := lC.comp continuous_snd
    have rP (w : ℝ × (ℝ × ℝ)) : 0 < rate m w := by
      unfold rate
      exact add_pos_of_pos_of_nonneg hα (mul_nonneg hm
        ((show 0 ≤ κ/2 by positivity).trans (le_max_right _ _)))
    have ratioC : Continuous (fun w => (rate m w + α)/(rate m w)) :=
      (rC.add continuous_const).div rC (fun w => (rP w).ne')
    have first : Continuous (fun w => -(2 * α * ((rate m w + α)/rate m w))/rate m w ^ 2) :=
      (ratioC.const_mul (2 * α)).neg.div (rC.pow 2) (fun w => pow_ne_zero _ (rP w).ne')
    have second : Continuous (fun w => 2 * lag w.2 * ((rate m w + α)/rate m w) ^ 2) :=
      (qC.const_mul 2).mul (ratioC.pow 2)
    have third : Continuous (fun w => Real.exp (-2 * rate m w * lag w.2)) :=
      Real.continuous_exp.comp ((rC.const_mul (-2)).fun_mul qC)
    unfold D
    simpa only [neg_div] using (first.fun_sub second).fun_mul third
  have gC : Continuous G := (wC.comp continuous_snd).mul
    ((((dc 4 (by norm_num)).mul_const 4).const_mul 6).add
      (((dc 8 (by norm_num)).mul_const 8).const_mul 9))
  have kd (z : ℝ × ℝ) (k : ℝ) (hk : k ∈ S) :
      HasDerivAt (C173.SpringProfile.twoTimeKernel α (lag z))
        (6 * (D (rate 4 (k, z)) (lag z) * 4) + 9 * (D (rate 8 (k, z)) (lag z) * 8)) k := by
    have hk₀ : 0 ≤ k := (show 0 ≤ κ/2 by positivity).trans hk.1
    have d4 : HasDerivAt (fun v : ℝ => α + 4 * v) 4 k := by
      simpa using ((hasDerivAt_id k).const_mul (4 : ℝ)).const_add α
    have d8 : HasDerivAt (fun v : ℝ => α + 8 * v) 8 k := by
      simpa using ((hasDerivAt_id k).const_mul (8 : ℝ)).const_add α
    have d₄ := (C173.SpringProfile.darkMode_derivative α (lag z) (α + 4 * k)
      (by positivity)).comp k d4
    have d₈ := (C173.SpringProfile.darkMode_derivative α (lag z) (α + 8 * k)
      (by positivity)).comp k d8
    change HasDerivAt (fun j : ℝ =>
      6 * C173.SpringProfile.darkMode α (lag z) (α + 4 * j) +
      9 * C173.SpringProfile.darkMode α (lag z) (α + 8 * j)) _ k
    simpa only [Function.comp_apply, rate, D, max_eq_left hk.1] using
      (d₄.const_mul 6).fun_add (d₈.const_mul 9)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (S ×ˢ X)).exists_bound_of_continuousOn gC.continuousOn
  have hI : Integrable (F κ) ν :=
    (fC κ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hDiff : ∀ᵐ z ∂ν, ∀ k ∈ S, HasDerivAt (fun j => F j z) (G (k, z)) k :=
    Filter.Eventually.of_forall fun z k hk => (kd z k hk).const_mul (W z)
  have hgM : ∀ᵐ z ∂ν, ∀ k ∈ S, ‖G (k, z)‖ ≤ B :=
    hX.mono fun z hz k hk => hB (k, z) ⟨hk, hz⟩
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := fun k z => G (k, z))
    hS (Filter.Eventually.of_forall fun k => (fC k).aestronglyMeasurable) hI
    (gC.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    hgM (integrable_const B) hDiff).2
  have ge (z : ℝ × ℝ) : G (κ, z) =
      W z * deriv (C173.SpringProfile.twoTimeKernel α (lag z)) κ := by
    unfold G
    rw [(kd z κ hκS).deriv]
  change HasDerivAt (fun k => (18/(16 : ℝ) ^ 4)*∫ z, F k z ∂ν)
      ((18/(16 : ℝ) ^ 4)*∫ z, W z * deriv (C173.SpringProfile.twoTimeKernel α (lag z)) κ ∂ν) κ
  simp_rw [← ge]
  exact hD.const_mul _

end C173.SpringBridge
