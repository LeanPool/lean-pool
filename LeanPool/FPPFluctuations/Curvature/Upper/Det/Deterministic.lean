/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import LeanPool.FPPFluctuations.Lattice.ScBal.Moments

/-! Identification of a deterministic field by transverse independence (pl:1172–1174). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
local notation "diag" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)

private theorem upper_det_continuous_eval (z : Plane) : Continuous (fun f : Field => f z) :=
  continuous_eval.comp (continuous_id.prodMk continuous_const)

private theorem upper_det_eval_moment (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j)) (Λ : ProbabilityMeasure Field)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
      (Config 1)) (U j))
      atTop (𝓝 Λ))
    (hinv : ∀ᵐ f ∂(Λ : Measure Field), ∀ (z : Plane) (s : ℝ), f (z + s • diag) = f z)
    (z : Plane)
    (hind : ∀ ε > (0 : ℝ), ∃ s : ℝ, ∀ᶠ j in atTop,
      ∃ A B : Config 1 → ℝ, Measurable A ∧ Measurable B ∧
        (∀ ω, |A ω| ≤ 2) ∧ (∀ ω, |B ω| ≤ 2) ∧ IndepFun A B P ∧
        P {ω | ε < |Real.arctan (U j ω z) - A ω|} ≤ ENNReal.ofReal ε ∧
        P {ω | ε < |Real.arctan (U j ω (z + s • diag)) - B ω|} ≤ ENNReal.ofReal ε) :
    ∃ r : ℝ, ∀ᵐ f ∂(Λ : Measure Field), f z = r := by
  let g (z : Plane) (f : Field) := Real.arctan (f z)
  have hg (z : Plane) : Continuous (g z) :=
    Real.continuous_arctan.comp (upper_det_continuous_eval z)
  have hb (z : Plane) (f : Field) : |g z f| ≤ 2 := sc_bal_abs_arctan_le _
  apply sc_bal_ae_arctan_eq_const (Λ : Measure Field) (fun f => f z)
    (upper_det_continuous_eval z).measurable
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / 40
  have hε : 0 < ε := div_pos hδ (by norm_num)
  obtain ⟨s, hs⟩ := hind ε hε
  let z' := z + s • diag
  have htest (v : Plane) := sc_bal_tendsto_integral_test P U hU Λ hlim (g v) (hg v) 2 (hb v)
  have hpair := sc_bal_tendsto_integral_test P U hU Λ hlim
    (fun f => g z f * g z' f) ((hg z).mul (hg z')) 4 (fun f => by
      rw [abs_mul]
      calc
        _ ≤ 2 * 2 := mul_le_mul (hb z f) (hb z' f) (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num)
  have hcov := (hpair.sub ((htest z).mul (htest z'))).abs
  have hle : |(∫ f, g z f * g z' f ∂(Λ : Measure Field)) -
      (∫ f, g z f ∂(Λ : Measure Field)) * (∫ f, g z' f ∂(Λ : Measure Field))| ≤ 40 * ε :=
    le_of_tendsto hcov (hs.mono fun j ⟨A, B, hA, hB, hAb, hBb, hI, h₁, h₂⟩ =>
      sc_bal_covariance_bound P ((hg z).measurable.comp (hU j))
        ((hg z').measurable.comp (hU j)) hA hB
        (fun ω => hb z (U j ω)) (fun ω => hb z' (U j ω)) hAb hBb hI hε.le h₁ h₂)
  have heq : g z' =ᵐ[(Λ : Measure Field)] g z :=
    hinv.mono fun f hf => congrArg Real.arctan (hf z s)
  rw [integral_congr_ae heq, integral_congr_ae (heq.mono fun f h => congrArg (g z f * ·) h)] at hle
  change _ ≤ 0 + δ
  convert hle using 1
  dsimp only [ε]
  ring

theorem upper_det_limit_deterministic (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j)) (Λ : ProbabilityMeasure Field)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
      (Config 1)) (U j))
      atTop (𝓝 Λ))
    (hinv : ∀ᵐ f ∂(Λ : Measure Field), ∀ (z : Plane) (s : ℝ), f (z + s • diag) = f z)
    (hind : ∀ (z : Plane) (ε : ℝ), 0 < ε → ∃ s : ℝ, ∀ᶠ j in atTop,
      ∃ A B : Config 1 → ℝ, Measurable A ∧ Measurable B ∧
        (∀ ω, |A ω| ≤ 2) ∧ (∀ ω, |B ω| ≤ 2) ∧ IndepFun A B P ∧
        P {ω | ε < |Real.arctan (U j ω z) - A ω|} ≤ ENNReal.ofReal ε ∧
        P {ω | ε < |Real.arctan (U j ω (z + s • diag)) - B ω|} ≤ ENNReal.ofReal ε) :
    ∃ f₀ : Field, ∀ᵐ f ∂(Λ : Measure Field), f = f₀ := by
  have heval (z : Plane) : ∃ r : ℝ, ∀ᵐ f ∂(Λ : Measure Field), f z = r :=
    upper_det_eval_moment P U hU Λ hlim hinv z (hind z)
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Plane
  choose r hr using fun n => heval (q n)
  have hae : ∀ᵐ f ∂(Λ : Measure Field), ∀ n, f (q n) = r n := ae_all_iff.mpr hr
  obtain ⟨f₀, hf₀⟩ := hae.exists
  refine ⟨f₀, hae.mono fun f hf => ?_⟩
  ext z
  have hc : IsClosed {y | f y = f₀ y} := isClosed_eq f.continuous f₀.continuous
  have hz : z ∈ closure (range q) := hq z
  exact closure_minimal (range_subset_iff.mpr fun n => (hf n).trans (hf₀ n).symm) hc hz

end FPPCurvature
