/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeMixedPartitionJets
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The genuine two-direction signed Hessian of the unrestricted B5 action -/
@[expose] public section
noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators

namespace C173.Call47
open Pathwise RootDensity Call46

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Exact native full B5 action evaluated at the trap/spring/quartic chart
coordinate, for the original full path. -/
def nativeGraphFullAction {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (θ : NativeGraphParams) : ℝ :=
  mixedFullAction K₀ (harmonicGraphMatrix G θ.1 θ.2.1) T θ.2.2 H (extendPath hH p)

/-- Signed first action derivative in a separate chart direction.
The endpoints and trace keep the signs of the unrestricted likelihood. -/
def nativeGraphActionSlope {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (θ v : NativeGraphParams) : ℝ :=
  mixedActionLinearScore K₀ (harmonicGraphMatrix G θ.1 θ.2.1)
    (harmonicGraphMatrix G v.1 v.2.1) T θ.2.2 v.2.2 H (extendPath hH p)

/-- Exact cross Hessian of the signed B5 action, with coefficient
(-1/(2T)) multiplying the integrated signed force inner product. It
is independent of the base chart point; the action has no higher
multivariate coefficients. -/
def nativeGraphActionCross {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (T : ℝ) (v w : NativeGraphParams) : ℝ :=
  -(∫ t in 0..H, ∑ i, mixedDirectionalForce (harmonicGraphMatrix G v.1 v.2.1)
      v.2.2 (extendPath hH p t) i *
    mixedDirectionalForce (harmonicGraphMatrix G w.1 w.2.1)
      w.2.2 (extendPath hH p t) i)/(2*T)

/-- Equality of the two orders of differentiation in the squared
signed-force action. -/
theorem nativeGraphActionCross_swap {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (T : ℝ) (v w : NativeGraphParams) :
    nativeGraphActionCross G hH p T v w = nativeGraphActionCross G hH p T w v := by
  simp only [nativeGraphActionCross,mul_comm]

private theorem graphMatrix_displacement (θ w : NativeGraphParams) (t : ℝ) :
    harmonicGraphMatrix G (θ+t • w).1 (θ+t • w).2.1 =
      affineStiffness (harmonicGraphMatrix G θ.1 θ.2.1) (harmonicGraphMatrix G w.1 w.2.1) t :=
  (harmonicGraphMatrix_affine G θ.1 θ.2.1 w.1 w.2.1 t).symm

private theorem graph_extraForce_displacement (K₀ : ι → ι → ℝ)
    (θ w : NativeGraphParams) (t : ℝ) (x : ι → ℝ) (i : ι) :
    extraForce K₀ (harmonicGraphMatrix G (θ+t • w).1 (θ+t • w).2.1)
        (θ+t • w).2.2 x i =
      extraForce K₀ (harmonicGraphMatrix G θ.1 θ.2.1) θ.2.2 x i +
        t*mixedDirectionalForce (harmonicGraphMatrix G w.1 w.2.1) w.2.2 x i := by
  rw [graphMatrix_displacement]
  have hh (j : ι) : affineStiffness (harmonicGraphMatrix G θ.1 θ.2.1)
      (harmonicGraphMatrix G w.1 w.2.1) t i j-K₀ i j =
        (harmonicGraphMatrix G θ.1 θ.2.1 i j-K₀ i j)+t*harmonicGraphMatrix G w.1 w.2.1 i j := by
    unfold affineStiffness
    ring
  have hu : (θ+t • w).2.2 = θ.2.2+t*w.2.2 := rfl
  simp only [extraForce,Call33.deltaForce,mixedDirectionalForce,hh,hu,add_mul,sum_add_distrib,
    mul_add,mul_sum,mul_assoc]
  ring

/-- Along one direction the native action slope in a possibly different
direction varies linearly by the literal mixed cross Hessian. -/
theorem nativeGraphActionSlope_affine_cross {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (θ v w : NativeGraphParams) (t : ℝ) :
    nativeGraphActionSlope G hH p K₀ T (θ+t • w) v =
      nativeGraphActionSlope G hH p K₀ T θ v + t*nativeGraphActionCross G hH p T v w := by
  let x := extendPath hH p
  let F (r : ℝ) (i : ι) := mixedDirectionalForce
    (harmonicGraphMatrix G v.1 v.2.1) v.2.2 (x r) i
  let W (r : ℝ) (i : ι) := mixedDirectionalForce
    (harmonicGraphMatrix G w.1 w.2.1) w.2.2 (x r) i
  let L (r : ℝ) (i : ι) := quarticForce K₀ 0 0 (x r) i +
    extraForce K₀ (harmonicGraphMatrix G θ.1 θ.2.1) θ.2.2 (x r) i
  let A (r : ℝ) := ∑ i, F r i * L r i
  let B (r : ℝ) := ∑ i, F r i * W r i
  have hx : Continuous x := (map_continuous p).comp continuous_projIcc
  have hF (i : ι) : Continuous (fun r ↦ F r i) := by
    have hh : Continuous (fun y : ι → ℝ ↦ mixedDirectionalForce
        (harmonicGraphMatrix G v.1 v.2.1) v.2.2 y i) := by
      unfold mixedDirectionalForce
      fun_prop
    exact hh.comp hx
  have hW (i : ι) : Continuous (fun r ↦ W r i) := by
    have hh : Continuous (fun y : ι → ℝ ↦ mixedDirectionalForce
        (harmonicGraphMatrix G w.1 w.2.1) w.2.2 y i) := by
      unfold mixedDirectionalForce
      fun_prop
    exact hh.comp hx
  have hL (i : ι) : Continuous (fun r ↦ L r i) := by
    have hh : Continuous (fun y : ι → ℝ ↦ extraForce K₀
        (harmonicGraphMatrix G θ.1 θ.2.1) θ.2.2 y i) := by
      unfold extraForce Call33.deltaForce
      fun_prop
    exact (((continuous_apply i).comp (continuous_quarticForce K₀ 0 0)).add hh).comp hx
  have hA : IntervalIntegrable A volume 0 H :=
    (continuous_finsetSum _ (fun i _ ↦ (hF i).mul (hL i))).intervalIntegrable _ _
  have hB : IntervalIntegrable B volume 0 H :=
    (continuous_finsetSum _ (fun i _ ↦ (hF i).mul (hW i))).intervalIntegrable _ _
  have hInt : (∫ r in 0..H, ∑ i, F r i*(quarticForce K₀ 0 0 (x r) i +
        extraForce K₀ (harmonicGraphMatrix G (θ+t • w).1 (θ+t • w).2.1)
          (θ+t • w).2.2 (x r) i)) = (∫ r in 0..H, A r)+t*(∫ r in 0..H, B r) := by
    have hp (r : ℝ) : (∑ i, F r i*(quarticForce K₀ 0 0 (x r) i +
          extraForce K₀ (harmonicGraphMatrix G (θ+t • w).1 (θ+t • w).2.1)
            (θ+t • w).2.2 (x r) i)) = A r+t*B r := by
      simp_rw [graph_extraForce_displacement G K₀]
      unfold A B L W
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    simp_rw [hp]
    rw [intervalIntegral.integral_add hA (hB.const_mul t),intervalIntegral.integral_const_mul]
  let C := -(quarticPotential (fun _ ↦ v.2.2) 0 (harmonicGraphMatrix G v.1 v.2.1) (x 0) +
      quarticPotential (fun _ ↦ v.2.2) 0 (harmonicGraphMatrix G v.1 v.2.1) (x H))/(2*T) +
    H*(∑ i, harmonicGraphMatrix G v.1 v.2.1 i i)/2 +
      (3*v.2.2/2)*(∫ r in 0..H, radiusSq (x r))
  change C-(∫ r in 0..H, ∑ i, F r i*(quarticForce K₀ 0 0 (x r) i +
        extraForce K₀ (harmonicGraphMatrix G (θ+t • w).1 (θ+t • w).2.1)
          (θ+t • w).2.2 (x r) i))/(2*T)
      = C-(∫ r in 0..H, A r)/(2*T)+t*(-(∫ r in 0..H, B r)/(2*T))
  rw [hInt]
  ring

/-- Exact relative mixed derivative, with the inserted direction
distinct from the original slope direction. -/
theorem nativeGraphActionSlope_hasDerivWithinAt_cross {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (θ v w : NativeGraphParams) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun z : ℝ ↦ nativeGraphActionSlope G hH p K₀ T (θ+z • w) v)
      (nativeGraphActionCross G hH p T v w) s t := by
  have h := ((hasDerivWithinAt_id t s).mul_const (nativeGraphActionCross G hH p T v w)).const_add
    (nativeGraphActionSlope G hH p K₀ T θ v)
  simp only [id_eq,one_mul] at h
  exact h.congr (fun z _ ↦ nativeGraphActionSlope_affine_cross G hH p K₀ T θ v w z)
    (nativeGraphActionSlope_affine_cross G hH p K₀ T θ v w t)

end C173.Call47
