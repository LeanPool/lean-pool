/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Joint

/-! # Approximating the two characteristic roots by rotating modes -/

@[expose] public section
namespace LeanMetric
open Filter Topology
noncomputable section

/-- Both distinct limiting roots are reached to arbitrary accuracy by
actual zeros of the original rotating determinant, along every sequence
of positive time steps and positive symbols going to zero. -/
theorem jointApproximation {t L : ℕ → ℝ} {A B r p x z : ℝ}
    (pa : 0 < A) (pb : 0 < B) (px : 0 < x) (xz : x < z)
    (low : leading (limitingRotor A) (limitingRotor B) r p x = 0)
    (high : leading (limitingRotor A) (limitingRotor B) r p z = 0)
    (ht : Tendsto t atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 0))
    (positive : ∀ n, 0 < t n ∧ 0 < L n) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ n in atTop, ∃ u v : ℝ, 0 < t n * L n * u ∧ t n * L n * u < t n * L n * v ∧
      |u - x| < ε ∧ |v - z| < ε ∧
      det (rotor (t n) A) (rotor (t n) B) r p (t n ^ 2 * L n) (t n * L n * u) = 0 ∧
      det (rotor (t n) A) (rotor (t n) B) r p (t n ^ 2 * L n) (t n * L n * v) = 0 := by
  let f := leading (limitingRotor A) (limitingRotor B) r p
  have form (y : ℝ) : f y = 4*Real.sqrt A*Real.sqrt B*(y-x)*(y-z) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (z-x)*(f y-4*Real.sqrt A*Real.sqrt B*(y-x)*(y-z))
      = 0 from ?_)).resolve_left (sub_ne_zero.mpr xz.ne')
    unfold f
    simp only [leading,limitingRotor] at *
    linear_combination (z-y)*low + (y-x)*high
  let d := min ε (min x ((z-x)/2))/2
  have dp : 0 < d := by unfold d; have := sub_pos.mpr xz; positivity
  have de : d < ε := by unfold d; linarith [min_le_left ε (min x ((z-x)/2))]
  have small : d < x ∧ 2*d < z-x := by
    have hh := min_le_right ε (min x ((z-x)/2))
    unfold d
    constructor <;> linarith [min_le_left x ((z-x)/2), min_le_right x ((z-x)/2)]
  have pos : 0 < 4*Real.sqrt A*Real.sqrt B := by positivity
  have s1 : 0 < f (x-d) := by
    rw [form]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg pos (by linarith)) (by linarith)
  have mid (y : ℝ) (l : x < y) (h : y < z) : f y < 0 := by
    rw [form]
    exact mul_neg_of_pos_of_neg (mul_pos pos (by linarith)) (by linarith)
  have s2 := mid (x+d) (by linarith) (by linarith [small.2])
  have s3 := mid (z-d) (by linarith [small.2]) (by linarith)
  have s4 : 0 < f (z+d) := by rw [form]; exact mul_pos (mul_pos pos (by linarith)) (by linarith)
  have conv := fun v : ℝ => joint_limit A B r p ht hL (tendsto_const_nhds (x:=v))
  filter_upwards [(conv (x-d)).eventually (lt_mem_nhds s1),
    (conv (x+d)).eventually (gt_mem_nhds s2), (conv (z-d)).eventually (gt_mem_nhds s3),
    (conv (z+d)).eventually (lt_mem_nhds s4)] with n a b c e
  let g := jointChar (t n) (L n) A B r p
  have hc : Continuous g := by unfold g jointChar rowZoom centered; fun_prop
  obtain ⟨u,⟨ul,ur⟩,eu⟩ := intermediate_value_Ioo' (by linarith : x-d ≤ x+d) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (g (x+d)) (g (x-d)) from ⟨b,a⟩)
  obtain ⟨v,⟨vl,vr⟩,ev⟩ := intermediate_value_Ioo (by linarith : z-d ≤ z+d) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (g (z-d)) (g (z+d)) from ⟨c,e⟩)
  have hn := mul_pos (positive n).1 (positive n).2
  refine ⟨u,v,mul_pos hn (by linarith [small.1]),
    mul_lt_mul_of_pos_left (by linarith [small.2]) hn,abs_lt.mpr ⟨by linarith,by linarith⟩,
    abs_lt.mpr ⟨by linarith,by linarith⟩,?_,?_⟩
  · rw [joint_exact,show jointChar (t n) (L n) A B r p u = 0 from eu,mul_zero]
  · rw [joint_exact,show jointChar (t n) (L n) A B r p v = 0 from ev,mul_zero]

/-- A selected root tending to y has a well-defined rest-subtracted
frequency readout on each carrier. Combine with spatial_refinement. -/
theorem carrierReadout {a t w : ℕ → ℝ} {Y : ℝ} (M i j k : ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 Y)) (nz : ∀ n, t n ≠ 0 ∧ a n ≠ 0) :
    Tendsto (fun n => shift (rotor (t n) M) (t n * raw19 (a n) i j k * w n)
      / ((t n) ^ 2 * (a n) ^ 2)) atTop
      (𝓝 (12 * (i ^ 2 + j ^ 2 + k ^ 2) * (2 * Real.sqrt M * Y))) := by
  obtain ⟨hr,hz⟩ := spatial_refinement ha i j k
  have hc : Continuous (fun z : ℝ × ℝ × ℝ => rowZoom z.1 z.2.1 M z.2.2) := by
    unfold rowZoom centered
    fun_prop
  have pair := ht.prodMk_nhds (hr.prodMk_nhds hw)
  have e : Tendsto (fun n => rowZoom (t n) (raw19 (a n) i j k) M (w n)) atTop
      (𝓝 (2*Real.sqrt M*Y)) := by
    have h := (hc.tendsto (0,0,Y)).comp pair
    change Tendsto (fun n => rowZoom (t n) (raw19 (a n) i j k) M (w n)) atTop
      (𝓝 (rowZoom 0 0 M Y)) at h
    rwa [show rowZoom 0 0 M Y = 2*Real.sqrt M*Y by simp [rowZoom]] at h
  apply (hz.mul e).congr'
  filter_upwards with n
  rw [rowZoom_exact,raw_zoom]
  obtain ⟨nt,na⟩ := nz n
  field_simp

/-- In the exterior the upper dimensionless coefficient solves
f² − (u+S)f + S = 0. A sign test for its derivative, with no division
by a small carrier or subtraction of nearly equal roots. -/
theorem positiveUpperSlope {f u S : ℝ → ℝ} {df du dS : ℝ}
    (hf : HasDerivAt f df 0) (hu : HasDerivAt u du 0) (hs : HasDerivAt S dS 0)
    (root : ∀ᶠ d in 𝓝 (0 : ℝ), f d * f d - (u d + S d) * f d + S d = 0)
    (upper : 0 < 2 * f 0 - u 0 - S 0)
    (change : 0 < du * f 0 + dS * (f 0 - 1)) : 0 < df := by
  have e := (((hf.mul hf).sub ((hu.add hs).mul hf)).add hs).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq root)
  simp only [Pi.add_apply] at e
  exact pos_of_mul_pos_left (show 0 < df*(2*f 0-u 0-S 0) by nlinarith) upper.le

end
end LeanMetric
