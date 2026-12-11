/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeStoppedWeightLimit

/-! # C173 Uniform Stop Grid -/

@[expose] public section

open Filter MeasureTheory Set Finset
open scoped NNReal Topology

namespace C173

noncomputable section

/-- Uniform deterministic physical grid with a positive number of cells. -/
def uniformStopGrid (H : ℝ≥0) (m j : ℕ) : ℝ≥0 := (j : ℝ≥0) * (H / (m + 1 : ℕ))

/-- The exact mesh of the uniform grid on a nonnegative physical horizon. -/
def uniformStopMesh (H : ℝ≥0) (m : ℕ) : ℝ := (H : ℝ) / (m + 1 : ℕ)

theorem uniformStopGrid_strictMono {H : ℝ≥0} (hH : 0 < H) (m : ℕ) :
    StrictMono (uniformStopGrid H m) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)

@[simp] theorem uniformStopGrid_zero (H : ℝ≥0) (m : ℕ) : uniformStopGrid H m 0 = 0 := by
  simp [uniformStopGrid]

@[simp] theorem uniformStopGrid_end (H : ℝ≥0) (m : ℕ) : uniformStopGrid H m (m + 1) = H := by
  have hn : ((m + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  unfold uniformStopGrid
  field_simp

theorem uniformStopGrid_step (H : ℝ≥0) (m j : ℕ) :
    (uniformStopGrid H m (j + 1) : ℝ) - uniformStopGrid H m j = uniformStopMesh H m := by
  simp only [uniformStopGrid, uniformStopMesh, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  ring

theorem uniformStopMesh_nonneg (H : ℝ≥0) (m : ℕ) : 0 ≤ uniformStopMesh H m := by
  unfold uniformStopMesh
  positivity

theorem uniformStopMesh_tendsto (H : ℝ≥0) : Tendsto (uniformStopMesh H) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (H : ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- The finite prefix length is measurable from the already measurable
left-endpoint events. -/
theorem nativeStopPrefix_measurable (path : GibbsQuarticPath P K 0 0 T)
    (R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) : Measurable (nativeStopPrefix path R τ t n) := by
  classical
  have he : nativeStopPrefix path R τ t n =
      fun w ↦ ∑ j ∈ range n, if w ∈ Call11.alive path R τ (t j) (t j).coe_nonneg then 1 else 0 := by
    funext w
    simp only [nativeStopPrefix, Finset.sum_boole, Nat.cast_id]
  rw [he]
  apply (range n).measurable_fun_sum
  intro j _
  exact measurable_const.piecewise
    ((path.past_le _ (t j).coe_nonneg) _ (Call11.measurable_alive path (t j).coe_nonneg))
    measurable_const

/-- The actual first radius stop is a.e. measurable via the right endpoints
of the active prefixes, with no continuity assumption on the stop functional. -/
theorem radiusStop_aemeasurable (path : GibbsQuarticPath P K 0 0 T)
    (R : ℝ) {H : ℝ≥0} (hH : 0 < H) : AEMeasurable (radiusStop path R H) P := by
  let t := uniformStopGrid H
  let q (m : ℕ) (w : Ω) := (t m (nativeStopPrefix path R H (t m) (m + 1) w) : ℝ)
  have hm (m : ℕ) : Measurable (q m) :=
    (measurable_of_countable (fun j ↦ (t m j : ℝ))).comp (nativeStopPrefix_measurable path R
      H (t m) _)
  refine aemeasurable_of_tendsto_metrizable_ae' (fun m ↦ (hm m).aemeasurable) ?_
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  filter_upwards [path.pathwise H hH'] with w hw
  have hshift : ContinuousOn (path.shifted w) (Icc 0 (H : ℝ)) :=
    continuousOn_pi.2 fun i s hs ↦ (hw.2 s hs i).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 (H : ℝ)) := hshift.add hw.1
  have hq (m : ℕ) : radiusStop path R H w ≤ q m w ∧ q m w - radiusStop path R H w ≤
    uniformStopMesh H m := by
    obtain ⟨k, hk, hact, hlow, hhigh⟩ := radius_stop_grid_prefix path (n := m + 1) hH'.le
      (uniformStopMesh_nonneg H m) w hc (uniformStopGrid_strictMono hH m).monotone
      (by simp) (by simp) (fun j _ ↦ le_of_eq (uniformStopGrid_step H m j))
    dsimp only [q]
    rw [nativeStopPrefix_eq path hk hact]
    exact ⟨hlow, hhigh⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h := fun m ↦ radiusStop path R H w + uniformStopMesh H m) tendsto_const_nhds ?_
    (fun m ↦ (hq m).1) (fun m ↦ by linarith only [(hq m).2])
  simpa only [add_zero] using (tendsto_const_nhds (x := radiusStop path R H w)).add
    (uniformStopMesh_tendsto H)

/-- The stopped density has an a.e. measurable representative from the
checked convergence of the native uniform grid. -/
theorem nativeStoppedWeight_aemeasurable [IsProbabilityMeasure P] (path : GibbsQuarticPath P
  K 0 0 T)
    (hT : 0 < T) (u R : ℝ) (hR : 0 ≤ R) {H : ℝ≥0} (hH : 0 < H) :
    AEMeasurable (nativeStoppedWeight path u R H) P := by
  have hn (v : ι → ℝ) : 0 ≤ gibbsNormalizer v 0 K T := integral_nonneg (fun _ ↦ Real.exp_nonneg _)
  have hc : 0 ≤ gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T :=
    div_nonneg (hn _) (hn _)
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  apply (native_stopped_weight_tendstoInMeasure path hT u R hR hH'
    (n := fun m ↦ m + 1) (t := uniformStopGrid H)
    (fun m ↦ (uniformStopGrid_strictMono hH m).monotone)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (uniformStopMesh_nonneg H)
    (fun m j _ ↦ le_of_eq (uniformStopGrid_step H m j)) (uniformStopMesh_tendsto H)).aemeasurable
  intro m
  simp_rw [nativeStoppedWeight_eq_exp, ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_nonneg _))]
  exact aemeasurable_const.mul (Real.continuous_exp.measurable.comp_aemeasurable
    (nativeStoppedLog_aemeasurable path u R H _ _))

end
end C173
