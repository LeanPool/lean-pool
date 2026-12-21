/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.HeatKernel
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.ConjugatingWeights
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.Coordinates
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral

/-! The ordered heat factors at the two equal continuum half-distances. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The two continuum heat factors at a middle height, with the conjugating weights split. -/
noncomputable def continuumHeatFactors {m : ℕ} (ξ : Fin m → ℝ) (i j : Fin m) (z : ℝ) :
    (Fin m × ℝ → ℝ) × (Fin m × ℝ → ℝ) :=
  let M := Real.sqrt (packedConjugatingWeight ξ (i, z) * packedConjugatingWeight ξ (j, z))
  if h : ξ i < ξ j then
    let t : TASEP.Positive := ⟨(ξ j - ξ i) / 2, div_pos (sub_pos.mpr h) (by norm_num)⟩
    (fun u => if u.1 = i then heatKernel t u.2 z * packedConjugatingWeight ξ u / M else 0,
     fun v => if v.1 = j then heatKernel t z v.2 * M / packedConjugatingWeight ξ v else 0)
  else (0, 0)

theorem heatTail_kernel_swap (t : TASEP.Positive) (u v : ℝ) :
    heatKernel t u v = heatKernel t v u := by
  unfold heatKernel
  rw [show (u - v) ^ 2 = (v - u) ^ 2 by ring]

theorem heatTail_continuum_measurable {m : ℕ} (ξ : Fin m → ℝ) (i j : Fin m) :
    Measurable (fun w : ℝ × (Fin m × ℝ) => (continuumHeatFactors ξ i j w.1).1 w.2) ∧
    Measurable (fun w : ℝ × (Fin m × ℝ) => (continuumHeatFactors ξ i j w.1).2 w.2) := by
  by_cases hij : ξ i < ξ j
  · let t : TASEP.Positive := ⟨(ξ j - ξ i) / 2, div_pos (sub_pos.mpr hij) two_pos⟩
    let X := ℝ × (Fin m × ℝ)
    have hM : Measurable (fun w : X => Real.sqrt
        (packedConjugatingWeight ξ (i, w.1) * packedConjugatingWeight ξ (j, w.1))) := by
      exact Real.continuous_sqrt.measurable.comp
        (((packedConjugatingWeight_measurable ξ).comp (measurable_const.prodMk measurable_fst)).mul
         ((packedConjugatingWeight_measurable ξ).comp (measurable_const.prodMk measurable_fst)))
    have hw := (packedConjugatingWeight_measurable ξ).comp (measurable_snd : Measurable (Prod.snd :
      X → _))
    have hheat : Continuous (fun w : ℝ × ℝ => heatKernel t w.1 w.2) := by
      unfold heatKernel
      fun_prop
    have hh₁ := hheat.measurable.comp
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst : Measurable (Prod.fst : X → ℝ)))
    have hh₂ := hheat.measurable.comp
      ((measurable_fst : Measurable (Prod.fst : X → ℝ)).prodMk (measurable_snd.comp measurable_snd))
    have htag (s : Fin m) : MeasurableSet {w : X | w.2.1 = s} :=
      (measurableSet_singleton s).preimage (measurable_fst.comp measurable_snd)
    simpa only [continuumHeatFactors, hij, dite_true, Function.comp_apply] using
      ⟨((hh₁.mul hw).div hM).ite (htag i) measurable_const,
       ((hh₂.mul hM).div hw).ite (htag j) measurable_const⟩
  · simp only [continuumHeatFactors, hij, dite_false, Pi.zero_apply]
    exact ⟨measurable_const, measurable_const⟩

theorem heatTail_continuum_convolution (t : TASEP.Positive) (u v : ℝ) :
    Integrable (fun z => heatKernel t u z * heatKernel t z v) ∧
      (∫ z, heatKernel t u z * heatKernel t z v) =
        heatKernel ⟨2 * t.val, mul_pos two_pos t.property⟩ u v := by
  let c := (u + v) / 2
  let β := (2 * t.val)⁻¹
  let B := Real.exp (-((u - v) ^ 2) / (8 * t.val)) / (4 * Real.pi * t.val)
  have ht : 0 < t.val := t.property
  have hβ : 0 < β := by dsimp [β]; positivity
  have hp : 0 < 4 * Real.pi * t.val := by positivity
  have hform (z : ℝ) : heatKernel t u z * heatKernel t z v =
      B * Real.exp (-β * (z - c) ^ 2) := by
    unfold heatKernel
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt hp.le, ← Real.exp_add]
    dsimp [B]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    dsimp [β, c]
    field_simp
    ring
  have hG := integrable_exp_neg_mul_sq hβ
  have hV : MeasurePreserving (fun z : ℝ => z + -c) volume volume :=
    measurePreserving_add_right volume (-c)
  have hI : Integrable (fun z : ℝ => Real.exp (-β * (z - c) ^ 2)) := by
    rw [show (fun z : ℝ => Real.exp (-β * (z - c) ^ 2)) =
        (fun z : ℝ => Real.exp (-β * z ^ 2)) ∘ (fun z => z + -c) by
          funext z; rw [Function.comp_apply, sub_eq_add_neg]]
    exact hV.integrable_comp_of_integrable hG
  simp_rw [hform]
  refine ⟨hI.const_mul _, ?_⟩
  rw [integral_const_mul, show (∫ z : ℝ, Real.exp (-β * (z - c) ^ 2)) =
      ∫ z : ℝ, Real.exp (-β * z ^ 2) by
        simpa only [sub_eq_add_neg] using
          integral_add_right_eq_self (fun z : ℝ => Real.exp (-β * z ^ 2)) (-c),
    integral_gaussian β]
  unfold heatKernel
  dsimp only [B, β]
  rw [div_inv_eq_mul, show 4 * (2 * t.val) = 8 * t.val by ring]
  have hS : Real.sqrt (4 * Real.pi * (2 * t.val)) * Real.sqrt (Real.pi * (2 * t.val)) =
      4 * Real.pi * t.val := by
    rw [show 4 * Real.pi * (2 * t.val) = 4 * (Real.pi * (2 * t.val)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
    rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hpos : 0 < Real.sqrt (4 * Real.pi * (2 * t.val)) := by positivity
  apply (eq_div_iff hpos.ne').mpr
  rw [mul_assoc, mul_comm (Real.sqrt (Real.pi * (2 * t.val))), hS, div_mul_cancel₀ _ hp.ne']

end KPZDirectedLandscape.KPZFixedPoint
