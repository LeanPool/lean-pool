/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ScForceCov
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Probability.Independence.InfinitePi
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! A probability lower bound for the heavy geodesic edge count gives a variance lower bound. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

private theorem scForce_measurableSet_heavyGeodesicEdge (v : ℝ≥0) (z : Vertex 1) (e : Edge 1) :
    MeasurableSet (scHeavyGeodesicEdge v z e) := by
  let paths (γ : (latticeGraph 1).Walk 0 z) : Set (Config 1) :=
    {ω | γ.IsPath} ∩ {ω | walkCost ω γ = passageTime ω 0 z} ∩ {ω | e.val ∈ γ.edges}
  have heq : scHeavyGeodesicEdge v z e = {ω | v ≤ ω e} ∩ ⋃ γ, paths γ := by
    ext ω
    simp only [scHeavyGeodesicEdge, mem_ofPred_eq, mem_inter_iff, mem_iUnion, paths, and_assoc]
  rw [heq]
  refine (measurableSet_le measurable_const (measurable_pi_apply e)).inter
    (MeasurableSet.iUnion fun γ => ?_)
  exact ((MeasurableSet.const _).inter
    (measurableSet_eq_fun (measurable_walkCost γ) (measurable_passageTime 0 z))).inter
      (MeasurableSet.const _)

private theorem scForce_half_count_le_sum_probability (P : Measure (Config 1))
    [IsProbabilityMeasure P] (v : ℝ≥0) (z : Vertex 1) (E : Finset (Edge 1)) (b : ℝ)
    (hb : 0 ≤ b) (hprob : ENNReal.ofReal (1 / 2) ≤ P {ω | b ≤
      ∑ e ∈ E, (scHeavyGeodesicEdge v z e).indicator (fun _ => (1 : ℝ)) ω}) :
    b / 2 ≤ ∑ e ∈ E, (P (scHeavyGeodesicEdge v z e)).toReal := by
  let G (e : Edge 1) := scHeavyGeodesicEdge v z e
  let Y (e : Edge 1) := (G e).indicator (fun _ => (1 : ℝ))
  let N (ω : Config 1) := ∑ e ∈ E, Y e ω
  let A : Set (Config 1) := {ω | b ≤ N ω}
  have hG (e : Edge 1) : MeasurableSet (G e) := scForce_measurableSet_heavyGeodesicEdge v z e
  have hY (e : Edge 1) : Integrable (Y e) P := (integrable_const 1).indicator (hG e)
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (Finset.measurable_sum E fun e _ => measurable_const.indicator (hG e))
  have hcount : ∫ ω, N ω ∂P = ∑ e ∈ E, (P (G e)).toReal := by
    change ∫ ω, (∑ e ∈ E, Y e ω) ∂P = _
    rw [integral_finsetSum _ (fun e _ => hY e)]
    exact Finset.sum_congr rfl fun e _ => integral_indicator_one (hG e)
  have hprob' : (1 / 2 : ℝ) ≤ (P A).toReal := by
    have h := ENNReal.toReal_mono (measure_ne_top P A) hprob
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hle : A.indicator (fun _ => b) ≤ N := by
    intro ω
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h]; exact h
    · rw [indicator_of_notMem h]
      exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  calc
    b / 2 = b * (1 / 2) := by ring
    _ ≤ b * (P A).toReal := mul_le_mul_of_nonneg_left hprob' hb
    _ = ∫ ω, A.indicator (fun _ => b) ω ∂P := by
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    _ ≤ ∫ ω, N ω ∂P := integral_mono ((integrable_const b).indicator hA)
      (integrable_finsetSum _ fun e _ => hY e) hle
    _ = _ := hcount

private theorem scForce_covariance_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    covariance X Y P ≤ Real.sqrt (variance X P) * Real.sqrt (variance Y P) := by
  let Xc (ω : Ω) := X ω - ∫ ξ, X ξ ∂P
  let Yc (ω : Ω) := Y ω - ∫ ξ, Y ξ ∂P
  have hXc : MemLp Xc 2 P := hX.sub (memLp_const _)
  have hYc : MemLp Yc 2 P := hY.sub (memLp_const _)
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := P) Real.HolderConjugate.two_two
    (f := Xc) (g := Yc) (by simpa using hXc) (by simpa using hYc)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hholder
  calc
    covariance X Y P = ∫ ω, Xc ω * Yc ω ∂P := rfl
    _ ≤ ∫ ω, |Xc ω| * |Yc ω| ∂P := integral_mono (hXc.integrable_mul hYc)
      (hXc.norm.integrable_mul hYc.norm) (fun ω => by rw [← abs_mul]; exact le_abs_self _)
    _ ≤ Real.sqrt (∫ ω, Xc ω ^ 2 ∂P) * Real.sqrt (∫ ω, Yc ω ^ 2 ∂P) := hholder
    _ = _ := by rw [variance_eq_integral hX.aemeasurable, variance_eq_integral hY.aemeasurable]

/-- Summing the single-coordinate covariance lower bounds and applying Cauchy–Schwarz. -/
theorem scForce_sq_count_le_card_mul_variance (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (v : ℝ≥0) (hv : minWeight F < v) (z : Vertex 1)
    (E : Finset (Edge 1)) (b : ℝ) (hb : 0 ≤ b)
    (hT : MemLp (fun ω => (passageTime ω 0 z : ℝ)) 2 P)
    (hprob : ENNReal.ofReal (1 / 2) ≤ P {ω | b ≤
      ∑ e ∈ E, (scHeavyGeodesicEdge v z e).indicator (fun _ => (1 : ℝ)) ω}) :
    let k := ((v : ℝ) - (minWeight F : ℝ)) / 2 * (F (Iic ((v + minWeight F) / 2))).toReal
    (k * (b / 2)) ^ 2 ≤ (E.card : ℝ) * variance (fun ω => (passageTime ω 0 z : ℝ)) P := by
  classical
  intro k
  let T (ω : Config 1) : ℝ := passageTime ω 0 z
  let I (e : Edge 1) (ω : Config 1) : ℝ := if v ≤ ω e then 1 else 0
  let S := ∑ e ∈ E, I e
  have hk : 0 ≤ k := mul_nonneg
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hv.le)) (by norm_num)) ENNReal.toReal_nonneg
  have hIv (e : Edge 1) : Measurable (I e) :=
    measurable_const.ite (measurableSet_le measurable_const (measurable_pi_apply e))
      measurable_const
  have hIbd (e : Edge 1) (ω : Config 1) : ‖I e ω‖ ≤ 1 := by
    by_cases h : v ≤ ω e <;> simp [I, h]
  have hI (e : Edge 1) : MemLp (I e) 2 P :=
    (hIv e).aestronglyMeasurable |> fun hm => MemLp.of_bound hm 1 (ae_of_all _ (hIbd e))
  have hS : MemLp S 2 P := memLp_finsetSum' _ fun e _ => hI e
  have hind : iIndepFun I P := by
    rw [IsIIDWeights.eq_infinitePi hP]
    exact iIndepFun_infinitePi fun _ =>
      measurable_const.ite (measurableSet_Ici (a := v)) measurable_const
  have hIvar (e : Edge 1) : variance (I e) P ≤ 1 := by
    refine (variance_le_expectation_sq (hIv e).aestronglyMeasurable).trans ?_
    have hsq : ∀ ω, I e ω ^ 2 ≤ (1 : ℝ) := by
      intro ω
      by_cases h : v ≤ ω e <;> simp [I, h]
    change (∫ ω, I e ω ^ 2 ∂P) ≤ 1
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (memLp_two_iff_integrable_sq (hI e).aestronglyMeasurable |>.mp (hI e))
        (integrable_const 1) hsq
  have hSvar : variance S P ≤ E.card := by
    change variance (∑ e ∈ E, I e) P ≤ _
    rw [IndepFun.variance_sum (fun e _ => hI e) (fun _ _ _ _ h => hind.indepFun h)]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum fun e (_ : e ∈ E) => hIvar e)
  have hlower : k * (b / 2) ≤ covariance T S P := calc
    _ ≤ k * ∑ e ∈ E, (P (scHeavyGeodesicEdge v z e)).toReal :=
      mul_le_mul_of_nonneg_left (scForce_half_count_le_sum_probability P v z E b hb hprob) hk
    _ = ∑ e ∈ E, k * (P (scHeavyGeodesicEdge v z e)).toReal := Finset.mul_sum ..
    _ ≤ ∑ e ∈ E, covariance T (I e) P := Finset.sum_le_sum fun e _ =>
      sc_covariance_ge_geodesic_edge_of_atom_lt_half F hexp hzero P hP v hv z e
    _ = _ := (covariance_sum_right' (fun e _ => hI e) hT).symm
  have hupper := hlower.trans (scForce_covariance_le_sqrt P hT hS)
  calc
    _ ≤ (Real.sqrt (variance T P) * Real.sqrt (variance S P)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hk (div_nonneg hb (by norm_num))) hupper 2
    _ = variance S P * variance T P := by
      rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _), mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hSvar (variance_nonneg _ _)

end FPPLattice

end
