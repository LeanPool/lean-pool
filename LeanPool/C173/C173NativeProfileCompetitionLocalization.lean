/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileIFTChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Forward control and competitive localization in the native profile box -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ContDiff
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- At fixed spring, use the original chart's regular-coordinate
distance, the sum of absolute trap/quartic displacements. -/
def nativeProfileRegularDist (x y : NativeGraphParams) : ℝ :=
  |x.1-y.1|+|x.2.2-y.2.2|

private theorem norm_le_regularDist_same_spring (x y : NativeGraphParams)
    (hk : x.2.1 = y.2.1) : ‖x-y‖ ≤ nativeProfileRegularDist x y := by
  change max ‖x.1-y.1‖ (max ‖x.2.1-y.2.1‖ ‖x.2.2-y.2.2‖) ≤ _
  rw [hk,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,nativeProfileRegularDist]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- The true B6 regularity gives a fixed small convex ball with uniform
forward Lipschitz control, expressed in the original regular coordinates. -/
theorem nativeProfile_forward_same_spring {f : NativeGraphParams → F} {b : NativeGraphParams}
    (hf : ContDiffAt ℝ 5 f b) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 ≤ L ∧ ∀ x ∈ Metric.closedBall b ε, ∀ y ∈ Metric.closedBall b ε,
      x.2.1 = y.2.1 → ‖f x-f y‖ ≤ L*nativeProfileRegularDist x y := by
  obtain ⟨K,s,hs,hL⟩ := (hf.of_le (by decide : (1:ℕ∞ω) ≤ 5)).exists_lipschitzOnWith
  obtain ⟨r,hr,hs'⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r/2,K,by positivity,K.coe_nonneg,?_⟩
  intro x hx y hy hxy
  have hsub : Metric.closedBall b (r/2) ⊆ s :=
    (Metric.closedBall_subset_ball (by linarith)).trans hs'
  have h := hL.dist_le_mul x (hsub hx) y (hsub hy)
  rw [dist_eq_norm,dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_le_regularDist_same_spring x y hxy) K.coe_nonneg)

/-- One exact inverse-coordinate step. Any competitor with fourth-order error
forces fourth-order proximity to the matched representative at its own
spring, both in regular coordinates and in the actual Hilbert norm.
No differentiable competitor path is assumed. -/
theorem nativeProfile_competitor_matches_at_spring {f : NativeGraphParams → F}
    {x y : NativeGraphParams} (A U target : F) {L B M g : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hInv : nativeProfileRegularDist x y ≤
      L * ‖nativeRegularReadout A U (f x) - nativeRegularReadout A U (f y)‖)
    (hForward : ‖f x - f y‖ ≤ B * nativeProfileRegularDist x y)
    (hMatch : nativeRegularReadout A U (f y) = nativeRegularReadout A U target)
    (hErr : ‖f x - target‖ ≤ M * g ^ 4) :
    nativeProfileRegularDist x y ≤ (L*‖nativeRegularReadout A U‖*M)*g ^ 4 ∧
      ‖f x-f y‖ ≤ (B*L*‖nativeRegularReadout A U‖*M)*g ^ 4 := by
  let R := nativeRegularReadout A U
  have h : nativeProfileRegularDist x y ≤ L*‖R (f x-target)‖ := by
    rw [map_sub]
    exact hInv.trans_eq (congrArg (fun z ↦ L*‖R (f x)-z‖) hMatch)
  have h' := h.trans (mul_le_mul_of_nonneg_left (R.le_opNorm (f x-target)) hL)
  have h'' := h'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hErr (norm_nonneg R)) hL)
  have hReg : nativeProfileRegularDist x y ≤ (L*‖R‖*M)*g ^ 4 := by
    convert h'' using 1; ring
  refine ⟨hReg,?_⟩
  have hOut := hForward.trans (mul_le_mul_of_nonneg_left hReg hB)
  convert hOut using 1; ring

/-- Baseline (O(g ^ 4)) for the matched profile. From the genuine T5
unshifted fourth-order root gap and native matching, the matched baseline
has fourth-order discrepancy, and its coordinates deviate from the
unshifted physical alternative by (O(g ^ 4)). -/
theorem nativeProfile_matched_baseline_bound {f : NativeGraphParams → F}
    {x y : NativeGraphParams} (A U target : F) {L B M g : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hInv : nativeProfileRegularDist x y ≤
      L * ‖nativeRegularReadout A U (f x) - nativeRegularReadout A U (f y)‖)
    (hForward : ‖f x - f y‖ ≤ B * nativeProfileRegularDist x y)
    (hMatch : nativeRegularReadout A U (f y) = nativeRegularReadout A U target)
    (hT5 : ‖f x - target‖ ≤ M * g ^ 4) :
    nativeProfileRegularDist x y ≤ (L*‖nativeRegularReadout A U‖*M)*g ^ 4 ∧
      ‖f y-target‖ ≤ (1+B*L*‖nativeRegularReadout A U‖)*M*g ^ 4 := by
  obtain ⟨hReg,hClose⟩ := nativeProfile_competitor_matches_at_spring A U target
    hL hB hInv hForward hMatch hT5
  refine ⟨hReg,?_⟩
  have h : ‖f y-target‖ ≤ ‖f y-f x‖+‖f x-target‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev (f y) (f x)] at h
  have h' := h.trans (add_le_add hClose hT5)
  convert h' using 1; ring

/-- Given the signed two-bump secant on the fixed spring interval, any
fourth-order competitor has second-order spring displacement. The
actual original scalar probe is used only via its bounded operator
norm and the physical secant inequality. This is a consumer, not a
claim proving the nonzero two-bump coefficient. -/
theorem nativeProfile_competitive_spring_bound (probe : F →L[ℝ] ℝ)
    {x y y₀ target : F} {k κ c g M B C : ℝ} (hc : 0 < c) (hg : 0 < g)
    (hSec : c * g ^ 2 * |k - κ| ≤ |probe y - probe y₀|)
    (hErr : ‖x - target‖ ≤ M * g ^ 4) (hSame : ‖x - y‖ ≤ B * g ^ 4)
    (hBase : ‖y₀ - target‖ ≤ C * g ^ 4) :
    |k-κ| ≤ (‖probe‖*(M+B+C)/c)*g ^ 2 := by
  have h1 : ‖y-y₀‖ ≤ ‖y-x‖+‖x-y₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h2 : ‖x-y₀‖ ≤ ‖x-target‖+‖target-y₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev y x] at h1
  rw [norm_sub_rev target y₀] at h2
  have h3 := h1.trans (add_le_add hSame (h2.trans (add_le_add hErr hBase)))
  have h4 : ‖y-y₀‖ ≤ (M+B+C)*g ^ 4 := by convert h3 using 1; ring
  have h5 : |probe y-probe y₀| ≤ ‖probe‖ * ‖y-y₀‖ := by
    rw [← map_sub,← Real.norm_eq_abs]
    exact probe.le_opNorm _
  have h6 := hSec.trans (h5.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg probe)))
  have hp : 0 < c*g ^ 2 := mul_pos hc (by positivity)
  rw [show (‖probe‖*(M+B+C)/c)*g ^ 2 = ‖probe‖*((M+B+C)*g ^ 4)/(c*g ^ 2) by
    field_simp [hc.ne',hg.ne']]
  exact (le_div_iff₀ hp).2 (by rw [mul_comm]; exact h6)

end C173.Call47
