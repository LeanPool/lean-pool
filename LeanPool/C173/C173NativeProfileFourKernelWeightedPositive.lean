/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourTimeKernelNative
public import LeanPool.C173.C173NativeProfileFourProbeCovarianceSign
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Strict nonzero weighted Appendix E four-time integral with actual bridge kernels -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace C173.Call47

open C173.SpringBridge

/-- The exact physical four-time coefficient has nonzero integral against
four compactly supported actual OU bridge covariance profiles. The
profiles are centered around four ordered interior dates of the same
physical window and supported on disjoint triples. No asserted kernel
sign throughout the window (or numerical certification) is used. -/
theorem nativeProfile_four_kernel_bridge_integral_nonzero {α κ T H : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) (hH : 0 < H) :
    ∃ (b : Fin 4 → ℝ) (r : ℝ), 0 < r ∧
      (∀ i, 0 < b i-r ∧ b i+r < H) ∧
      (∀ i j, i < j → b i+r < b j-r) ∧
      (∫ x : Fin 4 → ℝ,
        nativeProfileFourTimeKernel α κ x *
          ∏ i, brightBridgeCovariance α T (b i-r) (b i) (b i+r) (x i)) ≠ 0 := by
  classical
  obtain ⟨b,hb,hWin,hK⟩ := nativeProfile_four_time_kernel_interior_nonzero hα hκ hH
  let K := nativeProfileFourTimeKernel α κ
  let c : ℝ := if 0 < K b then 1 else -1
  have hc : 0 < c*K b := by
    by_cases h : 0 < K b
    · simpa only [c,ite_eq_left h,one_mul] using h
    · simp only [c,ite_eq_right h,neg_mul,one_mul,neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt h) hK
  have hC : Continuous (fun x ↦ c*K x) := continuous_const.mul
    (nativeProfile_four_time_kernel_continuous α κ)
  have hBall : {x | 0 < c*K x} ∈ 𝓝 b :=
    (show IsOpen ((fun x ↦ c*K x) ⁻¹' Ioi 0) from isOpen_Ioi.preimage hC).mem_nhds hc
  obtain ⟨ε,hε,hεS⟩ := Metric.mem_nhds_iff.mp hBall
  have hAll : ∀ᶠ d in 𝓝 (0:ℝ), (∀ i, 0 < b i-d ∧ b i+d < H) ∧
      ∀ i j, i < j → b i+d < b j-d := by
    refine Filter.Eventually.and ?_ ?_
    · apply eventually_all.2
      intro i
      have A : ∀ᶠ d in 𝓝 (0:ℝ), 0 < b i-d :=
        continuousAt_const.eventually_lt (show ContinuousAt (fun d : ℝ ↦ b i-d) 0 by fun_prop)
          (by simpa using (hWin i).1)
      have B : ∀ᶠ d in 𝓝 (0:ℝ), b i+d < H :=
        (show ContinuousAt (fun d : ℝ ↦ b i+d) 0 by fun_prop).eventually_lt continuousAt_const
          (by simpa using (hWin i).2)
      exact A.and B
    · apply eventually_all.2
      intro i
      apply eventually_all.2
      intro j
      by_cases hij : i < j
      · have A := (show ContinuousAt (fun d : ℝ ↦ b i+d) 0 by fun_prop).eventually_lt
          (show ContinuousAt (fun d : ℝ ↦ b j-d) 0 by fun_prop) (by simpa using hb hij)
        exact A.mono (fun _ h _ ↦ h)
      · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  obtain ⟨d,hd,hdS⟩ := Metric.mem_nhds_iff.mp hAll
  let r := min ε d/2
  have hr : 0 < r := half_pos (lt_min hε hd)
  have hrε : r < ε := (half_lt_self (lt_min hε hd)).trans_le (min_le_left _ _)
  have hrd : r < d := (half_lt_self (lt_min hε hd)).trans_le (min_le_right _ _)
  have ht := hdS (show r ∈ Metric.ball 0 d by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr])
  refine ⟨b,r,hr,ht.1,ht.2,?_⟩
  let A (i : Fin 4) := brightBridgeCovariance α T (b i-r) (b i) (b i+r)
  let f (x : Fin 4 → ℝ) : ℝ := (c*K x)*∏ i, A i (x i)
  have hA (i : Fin 4) : Continuous (A i) := bright_bridge_covariance_continuous α T _ _ _
  have hf : Continuous f := hC.mul (continuous_finsetProd _ fun i _ ↦ (hA i).comp
    (continuous_apply i))
  have ha (i : Fin 4) : b i-r < b i := sub_lt_self _ hr
  have hb' (i : Fin 4) : b i < b i+r := lt_add_of_pos_right _ hr
  have hFpos : 0 < f b := mul_pos hc (Finset.prod_pos fun i _ ↦
    bright_bridge_covariance_middle_pos hα hT (ha i) (hb' i))
  have hOutside (x : Fin 4 → ℝ) (hx : x ∉ Metric.closedBall b r) : f x = 0 := by
    have hx' : ¬ dist x b ≤ r := hx
    have hi : ∃ i, r < dist (x i) (b i) := by
      by_contra! h
      exact hx' ((dist_pi_le_iff hr.le).mpr h)
    obtain ⟨i,hi⟩ := hi
    rw [Real.dist_eq,lt_abs] at hi
    have hzi : A i (x i) = 0 := by
      rcases hi with hi | hi
      · exact bright_bridge_covariance_after α T (ha i).le (hb' i).le (by linarith)
      · exact bright_bridge_covariance_before α T (ha i).le (hb' i).le (by linarith)
    unfold f
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzi,mul_zero]
  have hSupport : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall b r)
      (fun x hx ↦ by by_contra h; exact hx (hOutside x h))
  have hNonneg (x : Fin 4 → ℝ) : 0 ≤ f x := by
    by_cases hx : x ∈ Metric.closedBall b r
    · have hx' : x ∈ Metric.ball b ε := (show dist x b ≤ r from hx).trans_lt hrε
      exact mul_nonneg (show 0 ≤ c*K x from (hεS hx').le) (Finset.prod_nonneg fun i _ ↦
        nativeProfile_bridge_covariance_nonneg hα hT.le (ha i).le (hb' i).le)
    · rw [hOutside x hx]
  have hInt : 0 < ∫ x : Fin 4 → ℝ, f x :=
    hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero hSupport hNonneg hFpos.ne'
  intro hzero
  have hEq (x : Fin 4 → ℝ) : f x = c*(K x*∏ i, A i (x i)) := mul_assoc _ _ _
  simp_rw [hEq] at hInt
  rw [integral_const_mul] at hInt
  change (∫ x : Fin 4 → ℝ, K x*∏ i, A i (x i)) = 0 at hzero
  rw [hzero,mul_zero] at hInt
  exact (lt_irrefl 0) hInt

end C173.Call47
