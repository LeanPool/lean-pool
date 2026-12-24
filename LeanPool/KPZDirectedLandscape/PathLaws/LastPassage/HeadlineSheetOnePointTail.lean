/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualOnePointTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHActualAiryPathLimit

/-! # Headline sheet one point tail -/

@[expose] public section

open Filter MeasureTheory Set
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- DOV `T:TW-airy`: the absolute one-point tail holds uniformly after scaling
by any positive duration, using the rectangle limits and the sheet coupling. -/
theorem airySheet_actual_scaled_one_point_tail
    (L : ProbabilityMeasure LineEnsemble) (hL : Tendsto paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheetLaw L σ) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (d : ℝ) (hd : 0 < d) (x y m : ℝ), 0 < m →
        (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).real
          {q | m * d ^ ((1 : ℝ) / 3) < |q (x,y) + (x-y)^2 / d|} ≤
          C * Real.exp (-a * m ^ ((3 : ℝ) / 2)) := by
  -- Uniqueness of the padded limit transports all rectangle certificates to L.
  obtain ⟨P, hP, _, hrect⟩ := rescaledMelon_actual_ordered_padded_path_limit paddedLaw
    (fun _ => ProbabilityMeasure.toMeasure_map _)
  have heq : P = L := tendsto_nhds_unique hP hL
  subst P
  obtain ⟨C, a, hC, ha, ht⟩ := airySheet_absolute_tail L hrect σ hσ
  refine ⟨2 * C, a, by positivity, ha, ?_⟩
  intro d hd x y m hm
  have hp : 0 < d ^ ((1 : ℝ)/3) := Real.rpow_pos_of_pos hd _
  have hpow : d^((1:ℝ)/3) * (d^(-(2:ℝ)/3))^2 = d⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
    norm_num
    exact Real.rpow_neg_one d
  -- The parabolic correction scales with the height.
  have hcenter (f : C(ℝ × ℝ, ℝ)) :
      continuumLandscapeScaleSheet d hd f (x,y) + (x-y)^2/d =
        d^((1:ℝ)/3) * (f (x*d^(-(2:ℝ)/3),y*d^(-(2:ℝ)/3)) +
          (x*d^(-(2:ℝ)/3)-y*d^(-(2:ℝ)/3))^2) := by
    change d^((1:ℝ)/3) * f (x*d^(-(2:ℝ)/3),y*d^(-(2:ℝ)/3)) + (x-y)^2/d = _
    have hpar : (x-y)^2/d = d^((1:ℝ)/3) *
        (x*d^(-(2:ℝ)/3)-y*d^(-(2:ℝ)/3))^2 := by
      calc
        _ = (x-y)^2 * d⁻¹ := div_eq_mul_inv _ _
        _ = _ := by rw [← hpow]; ring
    rw [hpar]
    ring
  have hscale : Measurable (continuumLandscapeScaleSheet d hd) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    change Measurable (fun f : C(ℝ × ℝ, ℝ) =>
      d ^ ((1 : ℝ)/3) * f (p.1 * d ^ (-(2 : ℝ)/3), p.2 * d ^ (-(2 : ℝ)/3)))
    exact measurable_const.mul (ContinuousMap.measurable_eval _)
  let A : Set C(ℝ × ℝ, ℝ) := {q | m * d^((1:ℝ)/3) < |q (x,y) + (x-y)^2/d|}
  let B : Set C(ℝ × ℝ, ℝ) := {f | m < |f (x*d^(-(2:ℝ)/3),y*d^(-(2:ℝ)/3)) +
    (x*d^(-(2:ℝ)/3)-y*d^(-(2:ℝ)/3))^2|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (((ContinuousMap.measurable_eval (x,y)).add measurable_const).abs)
  have hpre : continuumLandscapeScaleSheet d hd ⁻¹' A = B := by
    ext f
    simp only [Set.mem_preimage, A, B, mem_ofPred_eq, hcenter, abs_mul, abs_of_pos hp]
    rw [mul_comm (d ^ ((1 : ℝ)/3))]
    constructor <;> intro h <;> nlinarith
  -- Transfer the event and apply the unscaled estimate at the rescaled points.
  change (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).real A ≤ _
  simp only [measureReal_def, Measure.map_apply hscale hA, hpre]
  exact ht (x*d^(-(2:ℝ)/3)) (y*d^(-(2:ℝ)/3)) m hm

end PathLaws.DL
