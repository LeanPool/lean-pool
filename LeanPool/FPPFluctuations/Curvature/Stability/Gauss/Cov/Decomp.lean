/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Basic

/-! Reconstruction of Gaussian coordinates from an orthonormal family and its complement. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace FPPCurvature

private theorem dot_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : ι → ℝ) (w : κ → ι → ℝ) (c : κ → ℝ) :
    (∑ j, t j * (∑ k, c k * w k j)) = ∑ k, (∑ j, w k j * t j) * c k := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext k
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem charFun_map_toLp_gaussCov {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) (t : EuclideanSpace ℝ ι) :
    charFun (μ.map (WithLp.toLp 2)) t =
      ∫ x, Complex.exp ((↑(∑ j, t j * x j) : ℂ) * Complex.I) ∂μ := by
  rw [charFun_apply, integral_map]
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  · exact (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.aemeasurable
  · fun_prop

theorem measurePreserving_gaussIncrLaw_decomp (ι : Type*) [Fintype ι] (r : ℕ) (v : ℝ≥0)
    (w : Fin r → ι → ℝ) (hw : ∀ k l, ∑ j, w k j * w l j = if k = l then 1 else 0) :
    MeasurePreserving
      (fun p : (Fin r → ℝ) × (ι → ℝ) =>
        (∑ k, p.1 k • w k) + (p.2 - ∑ k, (∑ j, w k j * p.2 j) • w k))
      ((gaussIncrLaw (Fin r) v).prod (gaussIncrLaw ι v)) (gaussIncrLaw ι v) := by
  classical
  let μ := (gaussIncrLaw (Fin r) v).prod (gaussIncrLaw ι v)
  let F := fun p : (Fin r → ℝ) × (ι → ℝ) =>
    (∑ k, p.1 k • w k) + (p.2 - ∑ k, (∑ j, w k j * p.2 j) • w k)
  have hm : Measurable F := by
    apply Measurable.of_eval
    intro j
    simp only [F, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  refine ⟨hm, ?_⟩
  change μ.map F = gaussIncrLaw ι v
  have : IsFiniteMeasure (μ.map F) := μ.isFiniteMeasure_map _
  apply (charFun_eq_pi_iff (μ := fun _ : ι => gaussianReal 0 v)).mp
  intro t
  rw [← charFun_pi (μ := fun _ : ι => gaussianReal 0 v), ← gaussIncrLaw,
    charFun_map_toLp_gaussCov, charFun_map_toLp_gaussCov, integral_map hm.aemeasurable]
  · let b := fun k => ∑ j, w k j * t j
    let q := fun j => t j - ∑ k, b k * w k j
    have horth (k : Fin r) : (∑ j, w k j * q j) = 0 := by
      simp only [q, mul_sub, Finset.sum_sub_distrib, dot_sum_smul, hw]
      simp [b]
    have hnorm : (∑ k, b k ^ 2) + (∑ j, q j ^ 2) = ∑ j, t j ^ 2 := by
      have h₁ : (∑ j, t j * q j) = (∑ j, t j ^ 2) - ∑ k, b k ^ 2 := by
        simp only [q, mul_sub, Finset.sum_sub_distrib, dot_sum_smul, b, pow_two]
      have h₂ : (∑ j, q j * q j) = ∑ j, t j * q j := by
        calc
          (∑ j, q j * q j) = ∑ j, q j * (t j - ∑ k, b k * w k j) := rfl
          _ = (∑ j, q j * t j) - ∑ k, (∑ j, w k j * q j) * b k := by
            simp only [mul_sub, Finset.sum_sub_distrib, dot_sum_smul]
          _ = ∑ j, t j * q j := by simp [horth, mul_comm]
      simp only [pow_two] at h₁ ⊢
      linarith only [h₁, h₂]
    let X := fun x : Fin r → ℝ => ∑ k, b k * x k
    let Y := fun x : ι → ℝ => ∑ j, q j * x j
    have hscalar (p : (Fin r → ℝ) × (ι → ℝ)) :
        (∑ j, t j * F p j) = X p.1 + Y p.2 := by
      simp only [F, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, dot_sum_smul, X, Y, q]
      rw [add_right_inj]
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1
      calc
        (∑ k, (∑ j, w k j * t j) * (∑ j, w k j * p.2 j)) =
            ∑ k, (∑ j, w k j * p.2 j) * b k := by
          apply Finset.sum_congr rfl
          intro k _
          exact mul_comm _ _
        _ = ∑ j, (∑ k, b k * w k j) * p.2 j := by
          rw [← dot_sum_smul]
          exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have hXm : Measurable X := by unfold X; fun_prop
    have hYm : Measurable Y := by unfold Y; fun_prop
    have hX := (hasLaw_sum_mul_gaussIncrLaw (Fin r) v b).comp
      (measurePreserving_fst (μ := gaussIncrLaw (Fin r) v) (ν := gaussIncrLaw ι v)).hasLaw
    have hY := (hasLaw_sum_mul_gaussIncrLaw ι v q).comp
      (measurePreserving_snd (μ := gaussIncrLaw (Fin r) v) (ν := gaussIncrLaw ι v)).hasLaw
    have hl : HasLaw (fun p => ∑ j, t j * F p j)
        (gaussianReal 0 (Real.toNNReal (∑ j, t j ^ 2) * v)) μ := by
      have he := gaussianReal_add_gaussianReal_of_indepFun
        (indepFun_prod (μ := gaussIncrLaw (Fin r) v) (ν := gaussIncrLaw ι v) hXm hYm) hX hY
      rw [zero_add, ← add_mul, ← Real.toNNReal_add
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          hnorm] at he
      exact ⟨by fun_prop, by simpa only [hscalar, Pi.add_def] using he⟩
    exact (hl.integral_comp (f := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) (by
      fun_prop)).trans
      ((hasLaw_sum_mul_gaussIncrLaw ι v (fun j => t j)).integral_comp
        (f := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) (by fun_prop)).symm
  · exact Measurable.aestronglyMeasurable (by fun_prop)

end FPPCurvature
