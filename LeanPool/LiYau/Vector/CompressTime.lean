/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Volterra

/-! # Rescaling solutions of the integral equation -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LiYau.VectorForm
noncomputable section
namespace SmoothODE
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

local notation "K₀" => (ContinuousLinearMap.const ℝ (M:=E) Window)

/-- Scale time in the unit interval by the prescribed nonnegative factor. -/
def compress (a : Window) : C(Window,Window) :=
  ⟨fun s => clamp (a.val * s.val),clamp_continuous.comp
    (continuous_const.mul continuous_subtype_val)⟩

theorem compress_val (a s : Window) : (compress a s).val = a.val * s.val := by
  have b : a.val * s.val ∈ Window := by
    change -1 ≤ _ ∧ _ ≤ 1
    rw [← abs_le,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr a.property)).trans
      (abs_le.mpr s.property)
  exact congrArg Subtype.val (clamp_eq ⟨_,b⟩)

omit [CompleteSpace E] in
theorem compress_dist (a : Window) (w : PathSpace E) (x : E) :
    dist (w.comp (compress a)) (K₀ x) ≤ dist w (K₀ x) := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s =>
    (w - K₀ x).norm_coe_le_norm (compress a s)

theorem compress_integral (a s : Window) (f : PathSpace E) :
    volterra f (compress a s) = a.val • volterra (f.comp (compress a)) s := by
  rw [volterra_apply,volterra_apply,compress_val]
  have e : (∫ t in (0:ℝ)..s.val, (f.comp (compress a)) (clamp t)) =
      ∫ t in (0:ℝ)..s.val, f (clamp (a.val*t)) := by
    apply intervalIntegral.integral_congr
    intro t j
    have i : t ∈ Window :=
      (uIcc_subset_Icc (show (0:ℝ) ∈ Window by norm_num [Window]) s.property) j
    have k : clamp t = ⟨t,i⟩ := clamp_eq ⟨t,i⟩
    dsimp only
    rw [k]
    rfl
  rw [e,intervalIntegral.smul_integral_comp_mul_left (fun t => f (clamp t)),mul_zero]

/-- The Volterra integral equation with the given speed factor and initial point. -/
def Solves (f : C(E, E)) (z : ℝ × E) (w : PathSpace E) :=
  w = K₀ z.2 + z.1 • volterra (f.comp w)

variable {f : C(E, E)} {z : ℝ × E} {w : PathSpace E}

theorem Solves.compress_time (h : Solves f z w) (a : Window) :
    Solves f (z.1*a.val,z.2) (w.comp (compress a)) := by
  unfold Solves at h ⊢
  ext s
  have k := congrArg (fun p : PathSpace E => p (compress a s)) h
  change w (compress a s) = z.2 + z.1 • volterra (f.comp w) (compress a s) at k
  change w (compress a s) = z.2 + (z.1 * a.val) • volterra (f.comp (w.comp (compress a))) s
  rw [compress_integral, ← mul_smul] at k
  simpa only [ContinuousMap.comp_assoc] using k

theorem Solves.at_zero (h : Solves f z w) : w (clamp 0) = z.2 := by
  have k := DFunLike.congr_fun h (clamp 0)
  have i : clamp 0 = ⟨0,by norm_num [Window]⟩ := clamp_eq ⟨0,by norm_num [Window]⟩
  simpa [volterra_apply,i] using k


theorem scale_mem {t r : ℝ} (p : |t| < r) : t/r ∈ Window := by
  have b := lt_of_le_of_lt (abs_nonneg _) p
  apply abs_le.mp
  rw [abs_div,abs_of_pos b]
  exact (div_le_one b).mpr p.le

theorem Solves.time_deriv {t r : ℝ} {y : E} (h : Solves f (r, y) w)
    (p : |t| < r) :
    HasDerivAt (fun s => w (clamp (s/r))) (f (w (clamp (t/r)))) t := by
  have b := lt_of_le_of_lt (abs_nonneg _) p
  have c : Continuous (fun s => f (w (clamp (s/r)))) :=
    (f.comp w).continuous.comp (clamp_continuous.comp (continuous_id.div_const r))
  have d := intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable (0:ℝ) t) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply (d.const_add y).congr_of_eventuallyEq
  filter_upwards [isOpen_lt continuous_id.abs (continuous_const (y:=r)) |>.mem_nhds p] with s i
  have j : clamp (s/r) = ⟨s/r,scale_mem i⟩ := clamp_eq ⟨_,scale_mem i⟩
  have k := DFunLike.congr_fun h (clamp (s/r))
  change w _ = y + r • volterra (f.comp w) (clamp (s/r)) at k
  rw [k,volterra_apply,j]
  have e := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=s/r)
    (fun u => f (w (clamp (u/r)))) r
  simp only [mul_zero,mul_div_cancel₀ _ b.ne',mul_div_cancel_left₀ _ b.ne'] at e
  exact congrArg (y + ·) e

end SmoothODE
end
end LiYau.VectorForm
