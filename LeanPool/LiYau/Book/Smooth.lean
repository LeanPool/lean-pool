/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Order.CompletePartialOrder

/-! # Derivatives of averages against a translated test function -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal ContDiff
namespace LiYau.Book
noncomputable section
namespace Smooth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F φ : E → ℝ} {S : Set E} {x y : E}

/-- Euclidean convolution of a scalar function with a scalar smoothing kernel. -/
def avg (F φ : E → ℝ) : E → ℝ := convolution F φ (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem smooth (c : Continuous F) (p : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    Differentiable ℝ (avg F φ) := fun x =>
  (k.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) c.locallyIntegrable
    (p.of_le (by simp)) x).differentiableAt

theorem formula (c : Continuous F) (p : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (x v : E) :
    fderiv ℝ (avg F φ) x v =
      ∫ u, fderiv ℝ (fun y => φ (x-y)) u (-v) * F u := by
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have e := k.hasFDerivAt_convolution_right L c.locallyIntegrable
    (p.of_le (by simp)) x (μ := volume)
  have j := (k.fderiv ℝ).convolutionExists_right (ContinuousLinearMap.precompR E L)
    (c.locallyIntegrable (μ := volume)) (p.continuous_fderiv (by simp)) x
  unfold avg
  rw [e.fderiv,convolution,ContinuousLinearMap.integral_apply j]
  apply integral_congr_ae
  filter_upwards with u
  have a := (p.differentiable (by simp) (x-u)).hasFDerivAt.comp u
    ((hasFDerivAt_const (𝕜 := ℝ) x u).sub (hasFDerivAt_id (𝕜 := ℝ) u))
  change F u * (fderiv ℝ φ (x-u) v) =
    fderiv ℝ (φ ∘ (fun y => x - y)) u (-v) * F u
  rw [a.fderiv]
  simp [mul_comm]

/-- Unit directional bound for derivatives tested against smooth averaging kernels in `S`. -/
def Unit (S : Set E) (F : E → ℝ) : Prop :=
  ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
    (∀ x, 0 ≤ φ x) → (∫ x, φ x) = 1 → ∀ v : E,
      ‖∫ u, fderiv ℝ φ u (-v) * F u‖ ≤ ‖v‖


theorem Unit.bound (h : Unit S F) (c : Continuous F) (B : ContDiffBump (0 : E))
    (i : closedBall x B.rOut ⊆ S) :
    ‖fderiv ℝ (avg F (B.normed volume)) x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul,formula c B.contDiff_normed B.hasCompactSupport_normed]
  have s : tsupport (fun y => B.normed volume (x-y)) ⊆ closedBall x B.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have j : x-y ∈ tsupport (B.normed (volume : Measure E)) :=
      subset_tsupport _ hy
    rw [B.tsupport_normed_eq,mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm] at j
    exact j
  exact h _ (B.contDiff_normed.comp (contDiff_const.sub contDiff_id))
    (B.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)) (s.trans i)
    (fun _ => B.nonneg_normed _) ((integral_sub_left_eq_self _ _ x).trans B.integral_normed) v

theorem limit (c : Continuous F) {B : ℕ → ContDiffBump (0 : E)}
    (z : Tendsto (fun n => (B n).rOut) atTop (𝓝 0)) (x : E) :
    Tendsto (fun n => avg F ((B n).normed volume) x) atTop (𝓝 (F x)) := by
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have e : L.flip = L := by
    apply ContinuousLinearMap.ext; intro a; apply ContinuousLinearMap.ext; intro b
    exact mul_comm _ _
  have w (n : ℕ) : avg F ((B n).normed volume) x = convolution ((B n).normed volume) F L volume x :=
    congrFun (convolution_symm L e) x
  simp_rw [w]
  exact ContDiffBump.convolution_tendsto_right (g := fun _ => F) z
    (Eventually.of_forall fun _ => c.aestronglyMeasurable)
    ((c.tendsto x).comp tendsto_snd) tendsto_const_nhds


theorem Unit.lipschitz (h : Unit S F) (c : Continuous F) (o : IsOpen S) (k : Convex ℝ S) :
    LipschitzOnWith 1 F S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have j : IsCompact (segment ℝ y x) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r,p,i⟩ := j.exists_cthickening_subset_open o (k.segment_subset hy hx)
  obtain ⟨u,_,a,t⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  let B (n : ℕ) : ContDiffBump (0:E) :=
    ⟨u n / 2,u n,half_pos (a n),half_lt_self (a n)⟩
  have z : Tendsto (fun n => (B n).rOut) atTop (𝓝 0) := t.mono_right nhdsWithin_le_nhds
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one]
  refine le_of_tendsto ((limit c z x).sub (limit c z y)).norm ?_
  filter_upwards [z.eventually (gt_mem_nhds p)] with n hn
  refine Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => smooth c (B n).contDiff_normed (B n).hasCompactSupport_normed w)
    (fun w hw => h.bound c (B n) ?_) (convex_segment y x)
    (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  exact (closedBall_subset_closedBall hn.le).trans ((closedBall_subset_cthickening hw r).trans i)

end Smooth
end
end LiYau.Book
