/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Positive
public import LeanPool.LiYau.Interval.TimeIntegral

/-! # The Neumann integral operator is an L² contraction -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.Interval
noncomputable section

/-- Integrate a function against a row of the Neumann kernel. -/
def heat (t : ℝ) (f : X → ℝ) (x : X) := ∫ y, kernel t x y * f y

variable {t : ℝ} {f : X → ℝ}

lemma kernel_bound (ht : 0 < t) (x y : X) :
    ‖kernel t x y‖ ≤ ∑' n, timeBound 0 t n := by
  simpa only [timeSeries_zero] using timeSeries_bound 0 ht le_rfl x y

lemma row_integrable (ht : 0 < t) (hf : Integrable f volume) (x : X) :
    Integrable (fun y => kernel t x y * f y) volume :=
  hf.bdd_mul (kernel_slice ht x).aestronglyMeasurable (ae_of_all _ (kernel_bound ht x))

theorem heat_continuous (ht : 0 < t) (hf : Integrable f volume) : Continuous (heat t f) := by
  apply continuous_of_dominated (F := fun x y => kernel t x y * f y)
    (fun x => (row_integrable ht hf x).aestronglyMeasurable) _
    (hf.norm.const_mul (∑' n, timeBound 0 t n))
  · exact ae_of_all _ fun y =>
      ((kernel_slice ht y).congr (fun x => kernel_symm t y x)).mul continuous_const
  intro x
  exact ae_of_all _ fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (kernel_bound ht x y) (norm_nonneg _)

theorem heat_integral (ht : 0 < t) (hf : Integrable f volume) :
    (∫ x, heat t f x) = ∫ y, f y := by
  have hc : Continuous (fun q : X × X => kernel t q.1 q.2) :=
    kernel_continuous.comp_continuous (f := fun q : X × X => (t,q)) (by fun_prop)
      (fun q => ⟨ht,mem_univ _⟩)
  have hi := (hf.comp_snd (volume : Measure X)).bdd_mul hc.aestronglyMeasurable
    (ae_of_all _ fun q => kernel_bound ht q.1 q.2)
  unfold heat
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp_rw [kernel_symm t _ y,integral_mul_const,kernel_mass ht,one_mul]

/-- Integrate the tangent-line inequality at the row average. -/
theorem heat_sq_le (ht : 0 < t) (hf : MemLp f 2 volume) (x : X) :
    heat t f x ^ 2 ≤ heat t (fun y => f y ^ 2) x := by
  let m := heat t f x
  have hp := row_integrable ht (hf.integrable (by norm_num)) x
  have hq := row_integrable ht hf.integrable_sq x
  have hk := (kernel_slice ht x).integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _)
  have h := integral_mono ((hp.const_mul (2*m)).sub (hk.mul_const (m^2))) hq (by
    intro y
    change 2*m*(kernel t x y * f y) - kernel t x y * m^2 ≤ kernel t x y * f y ^ 2
    nlinarith only [mul_nonneg (kernel_pos ht x y).le (sq_nonneg (f y - m))])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hp.const_mul _) (hk.mul_const _),integral_const_mul,
    integral_mul_const,kernel_mass ht] at h
  change 2*m*m - 1*m^2 ≤ heat t (fun y => f y ^ 2) x at h
  change m^2 ≤ _
  linarith

theorem heat_memLp (ht : 0 < t) (hf : Integrable f volume) : MemLp (heat t f) 2 volume :=
  (heat_continuous ht hf).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem heat_contraction (ht : 0 < t) (hf : MemLp f 2 volume) :
    (∫ x, heat t f x ^ 2) ≤ ∫ x, f x ^ 2 := by
  refine le_trans ?_ (heat_integral ht hf.integrable_sq).le
  exact integral_mono (heat_memLp ht (hf.integrable (by norm_num))).integrable_sq
    ((heat_continuous ht hf.integrable_sq).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (heat_sq_le ht hf)

end
end LiYau.Interval
