/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Kernel
public import LeanPool.LiYau.Vector.Intrinsic
public import LeanPool.LiYau.Form.IntrinsicC

/-! # The standard distance and the Gaussian carré du champ -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ContDiff Manifold
namespace LiYau.OU
noncomputable section
open VectorForm

instance : γ.IsOpenPosMeasure := by
  constructor
  intro U o n h
  exact o.measure_ne_zero volume n (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)

/-- The energy-dominant measure witness for the Ornstein–Uhlenbeck form. -/
abbrev dom : dir.EnergyDominant := dominant adjoints

theorem travel (x : ℝ) {v : ℝ} (p : |v| ≤ 1) {r : ℝ} (j : 0 ≤ r) :
    Travel V x (x+r*v) r := by
  let f := fun t : ℝ => x+t*v
  have B : Travel V (f 0) (f r) r := by
    refine Travel.arc j (by unfold f;fun_prop) (fun t _ => ⟨fun _ => v,?_,?_⟩)
    · simpa using sq_le_sq.mpr (show |v| ≤ |(1:ℝ)| by simpa)
    have D : HasDerivAt f v t :=
      by simpa only [one_mul] using (((hasDerivAt_id' t).mul_const v).const_add x)
    unfold Velocity
    rw [Fintype.sum_unique]
    have Y : v • (V default).val (f t) = (show TangentSpace 𝓘(ℝ,ℝ) (f t) from v) := mul_one v
    rw [Y]
    exact D.hasFDerivAt.hasMFDerivAt
  simpa [f] using B

theorem control : ControlDistance V := by
  intro x y
  constructor
  · intro r hr
    rw [Real.dist_eq]
    exact Travel.bound hr (f:=id) contMDiff_id (by
      intro z
      simp [VectorForm.horizontalPair,horizontal_eq])
  intro r b
  rw [Real.dist_eq]
  by_cases h : x ≤ y
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    apply b
    simpa using travel x (v:=1) (by simp) (sub_nonneg.mpr h)
  rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]
  apply b
  simpa using travel x (v:=-1) (by simp) (sub_nonneg.mpr (le_of_not_ge h))

theorem intrinsic : dir.Intrinsic dom := control.intrinsic adjoints

theorem smooth_gamma {f : ℝ → ℝ} (c : ContDiff ℝ ∞ f) :
    ∀ᵐ y ∂γ, dir.localGamma dom f y = (deriv f y)^2 := by
  filter_upwards [gamma_smooth adjoints (contMDiff_iff_contDiff.mpr c)] with y hy
  rw [hy]
  simp [VectorForm.horizontalPair,horizontal_eq,sq]

theorem fails (A Λ δ : ℝ) (j : 0 ≤ δ) : ¬ dir.HasLY dom kernel A Λ δ := by
  intro H
  apply no_li_yau A Λ δ j
  intro t h x
  have C : ContDiff ℝ ∞ (fun z => log (kernel t x z)) := by
    simp only [kernel,log_exp,logK]
    fun_prop
  filter_upwards [H t h x,smooth_gamma C] with y hy g
  rw [← g,((kernel_time h x y).log (mehler.pos t h x y).ne').deriv,add_right_comm]
  rw [(kernel_time h x y).deriv] at hy
  exact hy
end
end LiYau.OU
