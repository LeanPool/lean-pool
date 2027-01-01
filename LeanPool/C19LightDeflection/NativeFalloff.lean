/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19LightDeflection.Persistence

/-! # NativeFalloff -/

@[expose] public section

noncomputable section
namespace LightDeflection
open LeanEinstein LeanEinstein.Stage2
/-- Point-source strength in the normalization of the measured clock. -/
def mu : ℝ := (12*D/χref)/(4*Real.pi*(12*D))

theorem mu_pos : 0 < mu := by
  have hp := background_interior.2.1
  unfold mu
  positivity

end LightDeflection
end

/-! Far-offset first variation for the native detector. No mode or
boundary transmission model is used. -/
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology Stage2

/-- Generalize the one-link shiftedKernel argument to every fixed route. -/
theorem fixedShift (k : CubicSite) :
    Tendsto (fun i => latticeRadius i*c19SliceKernel (i+k)) cofinite (𝓝 (1/(4*Real.pi))) := by
  have inj : Function.Injective (fun i : CubicSite => i+k) := fun _ _ h => add_right_cancel h
  have near := c19_slice_kernel_asymptotic.comp inj.tendsto_cofinite
  have zero := kernel_decay.comp inj.tendsto_cofinite
  have low := near.sub (zero.const_mul (latticeRadius k))
  have high := near.add (zero.const_mul (latticeRadius (-k)))
  simp only [Function.comp_def,mul_zero,sub_zero,add_zero] at low high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  all_goals
    filter_upwards [near.eventually_const_lt (by positivity : (0:ℝ)<1/(4*Real.pi))] with i hi
    have pos : 0 < c19SliceKernel (i+k) :=
      pos_of_mul_pos_right hi (lattice_radius_nonnegative _)
  · have h := lattice_radius_sub_add (i+k) i
    rw [show i+k-i = k by abel] at h
    linarith [mul_le_mul_of_nonneg_right h pos.le]
  · have h := lattice_radius_sub_add i (i+k)
    rw [show i-(i+k) = -k by abel] at h
    linarith [mul_le_mul_of_nonneg_right h pos.le]

theorem pairDecay (d e : C19Neighbor) :
    Tendsto (fun j => latticeRadius j * (viaRate j d - viaRate j e)) cofinite (𝓝 0) := by
  let v (u : C19Neighbor) : CubicSite := fun a => c19Coord a u
  have around (u : C19Neighbor) :
      Tendsto (fun j => latticeRadius j * c19SliceKernel (endSite j u))
        cofinite (𝓝 (1/(4*Real.pi))) := by
    apply (fixedShift (v 17 + v u)).congr'
    filter_upwards with j
    rw [← add_assoc]
    rfl
  have h := (((around d).sub (around e)).const_mul receiver).add
    (((fixedShift (v d)).sub (fixedShift (v e))).const_mul alternate)
  simp only [sub_self,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards with j
  rw [viaRate,viaRate,rateDifference]
  change _ * (_ - _) + _ * (latticeRadius j * c19SliceKernel (nb j d) -
    latticeRadius j * c19SliceKernel (nb j e)) = _
  ring

theorem earlyDecay :
    Tendsto (fun j => latticeRadius j * lateralRate j) cofinite (𝓝 0) := by
  have h := tendsto_finsetSum outerThree
    (fun d _ => (pairDecay d (flipDir d)).const_mul (c19Weight d ^ 2))
  simp only [mul_zero,Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards with j
  rw [lateralRate,Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- The actual early angle, with the first two readings accumulated. -/
def earlyAngle (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite) (s : ℝ) :=
  Real.arctan (turnRatio a e A j s)

theorem earlySlope (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}
    (h : isolated A j) (hj : 2 ≤ lateral j) :
    deriv (earlyAngle a e A j) 0 = tiltRate j := by
  have z : turnRatio a e A j 0 = 0 := by
    rw [turnRatio,(originReadings a e h).1,zero_div]
  have u := (Real.hasDerivAt_arctan _).comp 0 (turnDerivative a e h hj)
  unfold earlyAngle
  simpa [Function.comp_def,z] using u.deriv

/-- Coordinate distance from the origin to the line through j parallel
to (0,1,1). No conversion to a length in metres is assumed. -/
def impact (j : CubicSite) :=
  Real.sqrt ((j 0 : ℝ)^2 + (lateral j : ℝ)^2/2)

theorem impact_le (j : CubicSite) : impact j ≤ latticeRadius j := by
  have r : latticeRadius j = Real.sqrt ((j 0 : ℝ)^2+(j 1 : ℝ)^2+(j 2 : ℝ)^2) := by
    unfold latticeRadius
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs,sq_abs]
  rw [r,impact,lateral,Int.cast_sub]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg ((j 1 : ℝ)+(j 2 : ℝ))]

theorem impactDecay :
    Tendsto (fun j => impact j * lateralRate j) cofinite (𝓝 0) := by
  apply squeeze_zero_norm' _ (show Tendsto (fun j => ‖latticeRadius j*lateralRate j‖)
    cofinite (𝓝 0) by simpa using earlyDecay.norm)
  filter_upwards with j
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (lattice_radius_nonnegative _),
    Real.norm_of_nonneg (show 0 ≤ impact j by unfold impact; positivity)]
  exact mul_le_mul_of_nonneg_right (impact_le j) (norm_nonneg _)

/-- The weak two-update angular response is o(1/b) along any family
of allowed launches with coordinate impact b growing without bound.
Take the strength derivative first. The screen travels with the tip. -/
theorem nativeEarlyLimit (a : Launch) (e : ℝ) (j : ℕ → CubicSite) (A : ℕ → Patch)
    (grow : Tendsto (fun n => impact (j n)) atTop atTop)
    (iso : ∀ n, isolated (A n) (j n)) (off : ∀ n, 2 ≤ lateral (j n)) :
    Tendsto (fun n => impact (j n) * deriv (earlyAngle a e (A n) (j n)) 0 / mu)
      atTop (𝓝 0) := by
  have far : Tendsto j atTop cofinite := by
    intro S hS
    have hf : (Sᶜ : Set CubicSite).Finite := hS
    obtain ⟨R,hR⟩ := (hf.image impact).bddAbove
    change ∀ᶠ n in atTop, j n ∈ S
    filter_upwards [grow.eventually (eventually_gt_atTop R)] with n hn
    by_contra h
    exact (not_le.mpr hn) (hR ⟨j n,h,rfl⟩)
  have h := ((impactDecay.comp far).div_const (36*ambientWork)).div_const mu
  simp only [zero_div,Function.comp_def] at h
  apply h.congr'
  filter_upwards with n
  rw [earlySlope a e (iso n) (off n),tiltRate,mul_div_assoc]

end LightDeflection.Dynamic
