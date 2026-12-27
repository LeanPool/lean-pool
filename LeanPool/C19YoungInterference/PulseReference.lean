/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.ScreenPlacement
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # C19 sampling for a prepared outgoing pulse on a cleared periodic box -/

@[expose] public section

namespace YoungInterference.PulseReference

noncomputable section
open PeriodicSampling ScreenPlacement Radial ScreenPulse C19Core.CoarseGraining Filter
open scoped Topology

/-- Long-wave speed from the C19 transverse spring coefficient. -/
def speed : ℝ := Real.sqrt 12

theorem speed_pos : 0 < speed := by unfold speed; positivity

/-- Spatial Hessian of the outgoing reference, extended by zero at its center. -/
def spaceHessian (center : Point) (t : ℝ) (x : Point) : Hessian :=
  let r := separation x center
  if r = 0 then 0 else
    spatialHessian (x - center) r
      (firstRadius profile (deriv profile) speed t r)
      (secondRadius profile (deriv profile) (deriv (deriv profile)) speed t r)

private theorem line_radius (x v center : Point) (a : ℝ) :
    separation (line x v a) center = lineRadius (x - center) v a := by
  unfold separation lineRadius
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [line, Pi.sub_apply]
  ring

private theorem profile_deriv (t : ℝ) : HasDerivAt profile (deriv profile t) t :=
  (profile_smooth.differentiable (by decide) t).hasDerivAt

private theorem profile_second (t : ℝ) :
    HasDerivAt (deriv profile) (deriv (deriv profile) t) t := by
  have h : ContDiff ℝ 1 (deriv profile) :=
    (profile_smooth.of_le (m := 1 + 1) (by decide)).deriv'
  exact (h.differentiable (by decide) t).hasDerivAt

theorem space_curvature (center : Point) (t : ℝ) (ht : 0 ≤ t) (x : Point)
    (v : LeanDirac.C19Neighbor) :
    iteratedDeriv 2 (fun s => spherical profile speed center t (line x (direction v) s)) 0 =
      directionalCurvature (spaceHessian center t x) v := by
  let r := separation x center
  have hrn : 0 ≤ r := Real.sqrt_nonneg _
  by_cases hr : r = 0
  · have hclose : ∀ᶠ s : ℝ in 𝓝 0,
        separation (line x (direction v) s) center < speed * (t + 3 / 2) := by
      have hbase : separation (line x (direction v) 0) center < speed * (t + 3 / 2) := by
        rw [line_zero, show separation x center = 0 from hr]
        exact mul_pos speed_pos (by linarith)
      have hc : ContinuousAt (fun s : ℝ => separation (line x (direction v) s) center) 0 := by
        unfold separation line
        fun_prop
      exact hc.eventually (gt_mem_nhds hbase)
    have hzero : (fun s => spherical profile speed center t (line x (direction v) s)) =ᶠ[𝓝 0]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hclose] with s hs
      exact outgoing_shell_inner speed_pos hs
    rw [hzero.iteratedDeriv_eq 2]
    simp [spaceHessian, show separation x center = 0 from hr, directionalCurvature]
  · have hs : ∑ i, ((x - center) i) ^ 2 = r ^ 2 := by
      symm
      exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i - center i))
    have he := directional_wave_curvature profile (deriv profile) (deriv (deriv profile))
      speed t r (x - center) (direction v) speed_pos.ne' (lt_of_le_of_ne hrn (Ne.symm hr))
      hs profile_deriv profile_second
    have hz : separation x center ≠ 0 := hr
    simpa only [spherical, line_radius, spaceHessian, ite_eq_right hz, directionalCurvature,
      direction] using he

theorem time_curvature (center : Point) (t : ℝ) (x : Point) :
    iteratedDeriv 2 (fun s => spherical profile speed center (t + s) x) 0 =
      12 * trace (spaceHessian center t x) := by
  have hshift := congrFun (iteratedDeriv_comp_const_add 2
    (fun a => spherical profile speed center a x) t) 0
  rw [add_zero] at hshift
  rw [hshift]
  let r := separation x center
  by_cases hr : r = 0
  · simp [spherical, spaceHessian, show separation x center = 0 from hr, pulse, trace]
  · have hs : ∑ i, ((x - center) i) ^ 2 = r ^ 2 := by
      symm
      exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i - center i))
    have hz : separation x center ≠ 0 := hr
    simpa only [spherical, speed, spaceHessian, ite_eq_right hz] using
      (time_wave_curvature profile (deriv profile) (deriv (deriv profile)) t r (x - center)
        hr hs profile_deriv profile_second)

theorem space_smooth (L margin T : ℝ) (hL : 0 < L) (hm : 0 < margin) (hmL : margin < L)
    (center : Point)
    (hcenter : ∀ i, margin + speed * (T + 5 / 2) < center i ∧ center i < L - margin - speed * (T
      + 5 / 2))
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x v : Point) :
    ContDiff ℝ 4 (fun a => periodize L (spherical profile speed center) t (line x v a)) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  let z := foldPoint L (line x v a)
  have hg := periodize_line_germ_at L margin t hL hm hmL (spherical profile speed center)
    (spherical_clears L margin T speed t speed_pos ht.2 center hcenter) x v a
  have hc : ContDiff ℝ 4 (fun b => spherical profile speed center t (line z v b)) := by
    simpa only [spherical, line_radius] using outgoing_line_smooth speed_pos ht.1 (z - center) v
  have hd : ContDiff ℝ 4 (fun b : ℝ => b - a) := by fun_prop
  exact (hc.comp hd).contDiffAt.congr_of_eventuallyEq hg

private theorem fold_mem (L : ℝ) (hL : 0 < L) (x : Point) :
    foldPoint L x ∈ Set.Icc (0 : Point) (fun _ => L) := by
  constructor
  · intro i
    exact mul_nonneg hL.le (Int.fract_nonneg _)
  · intro i
    exact (mul_lt_mul_of_pos_left (Int.fract_lt_one (x i / L)) hL).le.trans_eq (mul_one _)

private theorem direction_norm (v : LeanDirac.C19Neighbor) : ‖direction v‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  fin_cases i <;> fin_cases v <;> norm_num [direction, LeanDirac.c19Coord]

/-- One explicit pulse supplies its own fourth-derivative and curvature
certificates uniformly in mesh size on its prescribed physical flight. -/
theorem periodic_pulse_reference (L margin T : ℝ) (hL : 0 < L) (hm : 0 < margin)
    (hmL : margin < L) (center : Point)
    (hcenter : ∀ i, margin + speed * (T + 5 / 2) < center i ∧ center i < L - margin - speed * (T
      + 5 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ref : Reference L T C C,
      ref.field = periodize L (spherical profile speed center) := by
  let K := Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : Point) (fun _ => L)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hf (q : ℝ × Point) (hq : q ∈ K) : -(3 / 2 : ℝ) < q.1 := by
    have ht := hq.1.1
    linarith
  obtain ⟨C, hC, hder⟩ := spherical_compact_fourth speed speed_pos center K hK hf
  let U := spherical profile speed center
  refine ⟨C, hC, ⟨periodize L U, (fun t x => spaceHessian center t (foldPoint L x)),
    periodize_periodic L hL.ne' U, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro t ht x v
    exact space_smooth L margin T hL hm hmL center hcenter t ht x (direction v)
  · intro t ht x v
    have hg := periodize_line_germ L margin t hL hm hmL U
      (spherical_clears L margin T speed t speed_pos ht.2 center hcenter) x (direction v)
    rw [hg.iteratedDeriv_eq 2]
    exact space_curvature center t ht.1 (foldPoint L x) v
  · intro t ht x v a
    let z := foldPoint L (line x (direction v) a)
    have hg := periodize_line_germ_at L margin t hL hm hmL U
      (spherical_clears L margin T speed t speed_pos ht.2 center hcenter) x (direction v) a
    rw [hg.iteratedDeriv_eq 4]
    change |iteratedDeriv 4 (fun b => U t (line z (direction v) (b - a))) a| ≤ C
    have hshift := congrFun (iteratedDeriv_comp_add_const 4
      (fun b => U t (line z (direction v) b)) (-a)) a
    change iteratedDeriv 4 (fun b => U t (line z (direction v) (b + -a))) a =
      iteratedDeriv 4 (fun b => U t (line z (direction v) b)) (a + -a) at hshift
    rw [add_neg_cancel] at hshift
    simp only [sub_eq_add_neg, hshift]
    have hk : (t, z) + (0 : ℝ) • (0, direction v) ∈ K := by
      rw [zero_smul, add_zero]
      exact ⟨ht, fold_mem L hL (line x (direction v) a)⟩
    have hv : ‖((0 : ℝ), direction v)‖ ≤ 1 := by
      simp [Prod.norm_def, direction_norm v]
    have hbound := hder (t,z) (0,direction v) 0 hk hv
    have he : (fun b : ℝ => U t (line z (direction v) b)) =
        (fun b : ℝ => U (t + b * 0) (z + b • direction v)) := by
      funext b
      rw [mul_zero, add_zero]
      congr 1
    rw [he]
    simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_zero, add_zero] using hbound
  · intro t x
    unfold periodize U spherical pulse
    exact (profile_smooth.comp (by fun_prop)).div_const _
  · intro t _ x
    exact time_curvature center t (foldPoint L x)
  · intro t x a ha
    let z := foldPoint L x
    have hk : (t,z) + a • (1, (0 : Point)) ∈ K := by
      change (t + a * 1, z + a • (0 : Point)) ∈ K
      simp only [mul_one, smul_zero, add_zero]
      exact ⟨ha, fold_mem L hL x⟩
    have hv : ‖((1 : ℝ), (0 : Point))‖ ≤ 1 := by simp [Prod.norm_def]
    have hbound := hder (t,z) (1,0) a hk hv
    change |iteratedDeriv 4 (fun s => U (t + s) z) a| ≤ C
    simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero, smul_eq_mul, mul_one] using hbound

end
end YoungInterference.PulseReference
