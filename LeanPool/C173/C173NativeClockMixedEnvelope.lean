/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeHarmonicClockEnvelope
public import LeanPool.C173.C173NativeHarmonicSpatialMoments
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Native exponential--polynomial mixed root-score domination -/
@[expose] public section
noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace C173.Call47
open Pathwise RootDensity

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}

omit [Fintype ι] in
private theorem integrable_convex_comp_clock [Finite ι] {H : ℝ} (clock : Measure (Horizon H))
    [IsProbabilityMeasure clock] (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ]
    (ν : Measure (ι → ℝ)) (he : ∀ t : Horizon H, HasLaw (fun p : StatePath ι H ↦ p t) ν μ)
    {f : (ι → ℝ) → ℝ} {g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {S : Set ℝ} (hS : IsClosed S) (hgs : ConvexOn ℝ S g) (hfs : ∀ x, f x ∈ S) (hav : ∀ p :
      StatePath ι H, 0 ≤ g (∫ t, f (p t) ∂clock))
    (hgi : Integrable (g ∘ f) ν) :
    Integrable (fun p : StatePath ι H ↦ g (∫ t, f (p t) ∂clock)) μ := by
  let : Fintype ι := Fintype.ofFinite ι
  let F (z : StatePath ι H × Horizon H) := g (f (z.1 z.2))
  have hF : Continuous F := (hg.comp hf).comp continuous_eval
  have hJoint : Integrable F (μ.prod clock) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall (fun t ↦ (he t).integrable_comp hgi), ?_⟩
    have heq (t : Horizon H) : (∫ p, ‖F (p, t)‖ ∂μ) = ∫ x, ‖g (f x)‖ ∂ν :=
      (he t).integral_comp (hg.comp hf).norm.aestronglyMeasurable
    rw [show (fun t ↦ ∫ p, ‖F (p, t)‖ ∂μ) = (fun _ ↦ ∫ x, ‖g (f x)‖ ∂ν) from funext heq]
    exact integrable_const _
  have hc : Continuous (fun z : StatePath ι H × Horizon H ↦ f (z.1 z.2)) :=
    hf.comp continuous_eval
  have hm := hc.aestronglyMeasurable.integral_prod_right' (μ := μ) (ν := clock)
  have hme : AEStronglyMeasurable (fun p : StatePath ι H ↦ g (∫ t, f (p t) ∂clock)) μ :=
    hg.comp_aestronglyMeasurable hm
  refine hJoint.integral_prod_left.mono' hme ?_
  filter_upwards with p
  have hfP : Integrable (fun t : Horizon H ↦ f (p t)) clock :=
    (hf.comp (map_continuous p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgP : Integrable (g ∘ fun t : Horizon H ↦ f (p t)) clock :=
    ((hg.comp hf).comp (map_continuous p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh := hgs.map_integral_le hg.continuousOn hS
    (Eventually.of_forall (fun t : Horizon H ↦ hfs (p t))) hfP hgP
  simpa only [Real.norm_of_nonneg (hav p)] using hh

private theorem integrable_harmonic_score_power
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    [IsProbabilityMeasure (gibbsMeasure 0 0 K T)] (n : ℕ) :
    Integrable (fun x : ι → ℝ ↦ (1 + M * radiusSq x ^ 3) ^ n) (gibbsMeasure 0 0 K T) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp only [pow_zero]
    exact integrable_const 1
  have hq : 3 * n ≠ 0 := Nat.mul_ne_zero (by decide) hn
  have hr : MemLp radiusSq ((3 * n : ℕ) : ℝ≥0∞) (gibbsMeasure 0 0 K T) :=
    memLp_finsetSum Finset.univ (fun i _ ↦ harmonic_gibbs_coordinate_pow_memLp K hK hT i 2
      (3 * n) hq)
  have hp : MemLp (fun x ↦ 1 + radiusSq x) ((3 * n : ℕ) : ℝ≥0∞) (gibbsMeasure 0 0 K T) :=
    (memLp_const 1).add hr
  have hc : Continuous (fun x : ι → ℝ ↦ (1 + M * radiusSq x ^ 3) ^ n) := by
    unfold radiusSq
    fun_prop
  refine (hp.integrable_norm_pow'.const_mul ((1 + M) ^ n)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hx : 0 ≤ radiusSq x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have h1 : (1 : ℝ) ≤ (1 + radiusSq x) ^ 3 := by
    calc
      (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hx]) 3
  have h3 : radiusSq x ^ 3 ≤ (1 + radiusSq x) ^ 3 :=
    pow_le_pow_left₀ hx (by linarith) 3
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ((1 + M) * (1 + radiusSq x) ^ 3) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ (1 + radiusSq x) ^ 3 + M * (1 + radiusSq x) ^ 3 :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h3 hM)
        _ = _ := by ring
    _ = (1 + M) ^ n * ‖1 + radiusSq x‖^(3 * n) := by
      rw [Real.norm_of_nonneg (by positivity), mul_pow, ← pow_mul]

/-- The mixed exponential--polynomial majorant consumes the true physical
harmonic path and any fixed probability clock, including the normalized
endpoint-augmented finite-horizon clock of Appendix B. -/
theorem integrable_native_mixed_clock_envelope [DecidableEq ι] [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T β M : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hβ₀ : 0 ≤ β)
    (hβ : 2 * β < α / (2 * T)) (hM : 0 ≤ M) (n : ℕ)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (clock : Measure (Horizon H)) [IsProbabilityMeasure clock] :
    Integrable (fun p : StatePath ι H ↦ Real.exp (β * ∫ t, radiusSq (p t) ∂clock) *
      (∫ t, 1 + M * radiusSq (p t) ^ 3 ∂clock) ^ n) (P.map (path.stateSegment H)) := by
  let K := harmonicGraphMatrix G α κ
  let Q := P.map (path.stateSegment H)
  let : IsProbabilityMeasure (gibbsMeasure 0 0 K T) :=
    path.state_initial.isProbabilityMeasure_iff.mp inferInstance
  have hK := harmonicGraphMatrix_posDef G hα hκ
  have he (t : Horizon H) : HasLaw (fun p : StatePath ι H ↦ p t) (gibbsMeasure 0 0 K T) Q :=
    native_harmonic_eval_stationary K hK hT path hind hH t
  let f (x : ι → ℝ) := 1 + M * radiusSq x ^ 3
  have hf : Continuous f := by unfold f radiusSq; fun_prop
  have hf₀ (x : ι → ℝ) : f x ∈ Ici 0 := by
    change 0 ≤ 1 + M * radiusSq x ^ 3
    have : 0 ≤ radiusSq x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
    positivity
  have hPoly (m : ℕ) : Integrable (fun p : StatePath ι H ↦ (∫ t, f (p t) ∂clock) ^ m) Q :=
    integrable_convex_comp_clock clock Q _ he hf (continuous_id.pow m)
      isClosed_Ici (convexOn_pow m) hf₀ (fun p ↦ pow_nonneg (integral_nonneg (fun t ↦ hf₀ (p
        t))) m) (integrable_harmonic_score_power K hK hT hM m)
  have hExp := integrable_exp_native_clock_energy G hα hκ hT
    (show β < α/(2 * T) by linarith only [hβ₀, hβ]) path hind hH clock
  have hExp2 := integrable_exp_native_clock_energy G hα hκ hT hβ path hind hH clock
  have h1 : MemLp (fun p : StatePath ι H ↦ Real.exp (β * ∫ t, radiusSq (p t) ∂clock)) 2 Q := by
    apply (memLp_two_iff_integrable_sq hExp.aestronglyMeasurable).2
    convert hExp2 using 1
    funext p
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h2 : MemLp (fun p : StatePath ι H ↦ (∫ t, f (p t) ∂clock) ^ n) 2 Q := by
    apply (memLp_two_iff_integrable_sq (hPoly n).aestronglyMeasurable).2
    simpa only [pow_mul] using hPoly (n * 2)
  exact h1.integrable_mul h2

end C173.Call47
