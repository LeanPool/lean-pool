/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Strong

/-! # Almost everywhere convergence of a subsequence of time mollifications -/

@[expose] public section

open MeasureTheory Set Filter Topology
namespace LiYau.FormData

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F}

theorem smooth_subsequence (hf : MemLp f 2 volume) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ t ∂volume,
      Tendsto (fun n => smoothTime f (kernel (p n)) t) atTop (𝓝 (f t)) := by
  let e := fun n t => ‖smoothTime f (kernel n) t - f t‖^2
  have ht : Tendsto (fun n => eLpNorm (e n - (0 : ℝ → ℝ)) 1 volume) atTop (𝓝 0) := by
    have l := ENNReal.tendsto_ofReal (smoothTime_L2 hf)
    rw [ENNReal.ofReal_zero] at l
    apply l.congr
    intro n
    have i := (smoothTime_error hf n).1
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm i.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => sq_nonneg _)]
    exact lintegral_congr_ae (ae_of_all _ fun _ => (Real.eNorm_of_nonneg (sq_nonneg _)).symm)
  obtain ⟨p,hp,l⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht).exists_seq_tendsto_ae
  refine ⟨p,hp,?_⟩
  filter_upwards [l] with t h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.eventually (gt_mem_nhds
    (show (0 : ℝ → ℝ) t < ε^2 from sq_pos_of_pos he))] with i hi
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) he.le).mp hi

end LiYau.FormData
