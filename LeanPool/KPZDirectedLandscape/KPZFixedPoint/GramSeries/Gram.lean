/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.MixedFubini
import LeanPool.KPZDirectedLandscape.Fredholm.Andreief.Integral
import LeanPool.KPZDirectedLandscape.Fredholm.Hadamard.Bound
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space

/-! Andréief and the Gram determinant bound give the L² norm of an evaluation determinant. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem rankOne_gram_det_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (v : Fin k → E) :
    (Matrix.gram ℝ v).det ≤ ∏ i, ‖v i‖ ^ 2 := by
  classical
  by_cases hv : LinearIndependent ℝ v
  · let S := Submodule.span ℝ (range v)
    have hdim : Module.finrank ℝ S = k :=
      (finrank_span_eq_card hv).trans (Fintype.card_fin k)
    have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range v)
    let w (i : Fin k) : S := ⟨v i, Submodule.subset_span (mem_range_self i)⟩
    let b := (stdOrthonormalBasis ℝ S).reindex (finCongr hdim)
    let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => b.repr (w j) i
    have hg : Matrix.gram ℝ v = Aᴴ * A := by
      calc
        Matrix.gram ℝ v = Matrix.gram ℝ w := by ext i j; rfl
        _ = Aᴴ * A := Matrix.gram_eq_conjTranspose_mul b w
    have ha : ‖A.det‖ ≤ ∏ i, ‖v i‖ := by
      have hh := Fredholm.norm_det_le_prod_row_norm A.transpose
      rw [Matrix.det_transpose] at hh
      refine hh.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
      change Real.sqrt (∑ j, ‖b.repr (w i) j‖ ^ 2) = ‖w i‖
      simp only [b.repr_apply_apply, b.sum_sq_norm_inner_right, Real.sqrt_sq (norm_nonneg _)]
    rw [hg, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, ← sq,
      ← sq_abs, ← Real.norm_eq_abs, Finset.prod_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ha _
  · rw [not_ne_iff.mp (mt Matrix.det_gram_ne_zero_iff_linearIndependent.mp hv)]
    exact Finset.prod_nonneg fun _ _ => sq_nonneg _

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {k : ℕ}

private theorem rankOne_eval_sq {μ : Measure X} [SigmaFinite μ] (a : Fin k → X → ℝ)
    (ha : ∀ i, StronglyMeasurable (a i))
    (h2 : ∀ i, Integrable (fun x => a i x ^ 2) μ) :
    Integrable (fun z => rankOneEvalDet a z ^ 2) (Fredholm.tupleMeasure μ k) ∧
      (∫ z, rankOneEvalDet a z ^ 2 ∂Fredholm.tupleMeasure μ k) ≤
        (k.factorial : ℝ) * ∏ i, ∫ x, a i x ^ 2 ∂μ := by
  have hm (i : Fin k) : MemLp (a i) 2 μ :=
    (memLp_two_iff_integrable_sq (ha i).aestronglyMeasurable).2 (h2 i)
  let v (i : Fin k) := (hm i).toLp (a i)
  have hc (i j : Fin k) : (∫ x, a i x * a j x ∂μ) = inner ℝ (v i) (v j) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hm i).coeFn_toLp, (hm j).coeFn_toLp] with x hi hj
    rw [show v i x = a i x from hi, show v j x = a j x from hj, real_inner_comm,
      RCLike.inner_apply]
    simp
  have hg : (Matrix.of fun i j => ∫ x, a i x * a j x ∂μ) = Matrix.gram ℝ v := by
    ext i j
    exact hc i j
  have hnorm (i : Fin k) : ‖v i‖ ^ 2 = ∫ x, a i x ^ 2 ∂μ := by
    simpa only [real_inner_self_eq_norm_mul_norm, pow_two] using (hc i i).symm
  have h := Fredholm.integral_det_mul_eq_factorial_mul_det_integral μ a a
    (fun i j => (hm i).integrable_mul (hm j))
  have he (z : Fin k → X) :
      (Matrix.of fun i j => a j (z i)).det = (Matrix.of fun i j => a i (z j)).det :=
    Matrix.det_transpose _
  simp only [he, ← pow_two] at h
  change Integrable (fun z => rankOneEvalDet a z ^ 2) (Fredholm.tupleMeasure μ k) ∧
    (∫ z, rankOneEvalDet a z ^ 2 ∂Fredholm.tupleMeasure μ k) =
        (k.factorial : ℝ) * (Matrix.of fun i j => ∫ x, a i x * a j x ∂μ).det at h
  refine ⟨h.1, ?_⟩
  rw [h.2, hg, ← Finset.prod_congr rfl (fun i _ => hnorm i)]
  exact mul_le_mul_of_nonneg_left (rankOne_gram_det_le v) (Nat.cast_nonneg _)

theorem rankOne_evalProduct_section {μ : Measure X} [SigmaFinite μ] {f : RankOneFamily X Θ}
    (hf : RankOneIntegrable μ f) (t : Fin k → Θ)
    (ht : ∀ i, Integrable (fun x => f.left (t i) x ^ 2) μ ∧
      Integrable (fun x => f.right (t i) x ^ 2) μ) :
    Integrable (rankOneEvalProduct f t) (Fredholm.tupleMeasure μ k) ∧
      (∫ z, ‖rankOneEvalProduct f t z‖ ∂Fredholm.tupleMeasure μ k) ≤
        (k.factorial : ℝ) * ∏ i, rankOneWeight μ f (t i) := by
  let ν := Fredholm.tupleMeasure μ k
  let a := fun i => f.left (t i)
  let b := fun i => f.right (t i)
  let A := rankOneEvalDet a
  let B := rankOneEvalDet b
  have ha := rankOne_eval_sq a (fun i =>
    hf.measurable_left.comp_measurable (measurable_const.prodMk measurable_id)) (fun i => (ht i).1)
  have hb := rankOne_eval_sq b (fun i =>
    hf.measurable_right.comp_measurable (measurable_const.prodMk measurable_id)) (fun i => (ht i).2)
  have hA : AEStronglyMeasurable A ν :=
    ((rankOneEvalDet_measurable hf.measurable_left).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hB : AEStronglyMeasurable B ν :=
    ((rankOneEvalDet_measurable hf.measurable_right).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hAlp : MemLp A 2 ν := (memLp_two_iff_integrable_sq hA).2 ha.1
  have hBlp : MemLp B 2 ν := (memLp_two_iff_integrable_sq hB).2 hb.1
  refine ⟨hAlp.integrable_mul hBlp, ?_⟩
  have htwo : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) htwo
    (Eventually.of_forall fun z => norm_nonneg (A z)) (Eventually.of_forall fun z => norm_nonneg (B
      z))
    (by simpa using hAlp.norm) (by simpa using hBlp.norm)
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hcs
  change (∫ z, ‖A z * B z‖ ∂ν) ≤ _
  simp only [norm_mul]
  refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt ha.2) (Real.sqrt_le_sqrt hb.2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [Real.sqrt_prod _ (fun i _ => integral_nonneg fun x => sq_nonneg (a i x)),
    Real.sqrt_prod _ (fun i _ => integral_nonneg fun x => sq_nonneg (b i x)),
    ← Finset.prod_mul_distrib]
  rfl

end KPZDirectedLandscape.KPZFixedPoint
