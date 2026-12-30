/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.PowTest
import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Lattice.PowDirect.Tests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Free and strip passage-time tests in expanding squares about the origin. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem profileRoot_scale_covers {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : (m : ℝ) ≤ s) :
    ∃ j : ℕ, s ≤ ((m * 2 ^ j : ℕ) : ℝ) ∧ ((m * 2 ^ j : ℕ) : ℝ) ≤ 2 * s := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs' : 1 ≤ s / (m : ℝ) := (le_div_iff₀ hm₀).mpr (by rw [one_mul]; exact hs)
  obtain ⟨r, ⟨j, rfl⟩, hlo, hhi⟩ := pow_direct_exists_dyadic_ge hs'
  push_cast at hlo hhi
  refine ⟨j, ?_, ?_⟩
  all_goals push_cast
  · rw [mul_comm (m : ℝ)]
    exact (div_le_iff₀ hm₀).mp hlo
  · calc
      _ = (2 : ℝ) ^ j * m := mul_comm _ _
      _ ≤ (2 * (s / m)) * m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hm₀.le
      _ = 2 * s := by rw [mul_assoc, div_mul_cancel₀ _ hm₀.ne']

private theorem profileRoot_pow_add_bound {q : ℝ} (hq : 1 ≤ q) (j : ℕ) :
    1 + (q - 1) * j ≤ q ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ q by linarith)
    have h' := mul_nonneg (sq_nonneg (q - 1)) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    nlinarith only [h, h']

private theorem profileRoot_dyadic_decay {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (j : ℕ) :
    Real.exp (-(c * (((m * 2 ^ j : ℕ) : ℝ) ^ (3 / 5 : ℝ)))) ≤
      Real.exp (-(c * (m : ℝ) ^ (3 / 5 : ℝ))) *
        Real.exp (-(c * ((2 : ℝ) ^ (3 / 5 : ℝ) - 1)) * (j : ℝ)) := by
  let q := (2 : ℝ) ^ (3 / 5 : ℝ)
  let a := (m : ℝ) ^ (3 / 5 : ℝ)
  have hq : 1 ≤ q := Real.one_le_rpow (by norm_num) (by norm_num)
  have ha : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
  have hscale : (((m * 2 ^ j : ℕ) : ℝ) ^ (3 / 5 : ℝ)) = a * q ^ j := by
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0 :
      ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ)]
  have h := mul_le_mul_of_nonneg_left (profileRoot_pow_add_bound hq j)
    (show 0 ≤ c * a by positivity)
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (mul_nonneg hc.le (sub_nonneg.mpr hq))) (Nat.cast_nonneg j)
  rw [← Real.exp_add, hscale]
  apply Real.exp_le_exp.mpr
  nlinarith only [h, h']

/-- Radial bound on the deviation of passage times from the norm over the specified pairs. -/
@[expose] def ProfileRootRadialGood (μ : PtNorm 1) (N m : ℕ) (B : ℝ)
    (x : Vertex 1) (ω : Config 1) : Prop :=
  ∀ u v : Vertex 1,
    let r := max (m : ℝ) (‖point u - point x‖ + ‖point v - point x‖)
    |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤ B * r ^ (9 / 10 : ℝ) ∧
      (InStrip 0 N u → InStrip 0 N v → 10 * (2 * r) ^ (9 / 10 : ℝ) ≤ N →
        |(stripTime 0 N ω u v).toReal - μ.val (point v - point u)| ≤ B * r ^ (9 / 10 : ℝ))

/-- The probability of failure decays in the initial radius, uniformly in the strip width. -/
theorem exists_measure_profileRoot_radial_fail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (m₀ : ℕ) (B c C : ℝ), 1 ≤ m₀ ∧ 0 < B ∧ 0 < c ∧ 0 < C ∧
      ∀ (m : ℕ), m₀ ≤ m → ∀ N : ℕ, 2 ≤ N → ∀ x : Vertex 1,
        P {ω | ¬ ProfileRootRadialGood μ N m B x ω} ≤
        ENNReal.ofReal (C * Real.exp (-(c * (m : ℝ) ^ (3 / 5 : ℝ)))) := by
  obtain ⟨K, r₀, A, c, C, δ₀, hK, hr₀, hA, hc, hC, hδ₀, _, hprob, hbounds⟩ :=
    pow_measure_localTest_fail_of_exp F hU.exp_moment hU.assumptionW P hP μ hμ
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually
      (eventually_le_nhds hδ₀))
  let m₀ := max r₀ ⌈R⌉₊
  let b := c * ((2 : ℝ) ^ (3 / 5 : ℝ) - 1)
  have hb : 0 < b := mul_pos hc (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num)))
  let f (j : ℕ) := Real.exp (-b * (j : ℝ))
  have hsum : Summable f := by
    simpa only [f, mul_comm (-b)] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hb)
  have hf : ∀ j, 0 ≤ f j := fun _ => Real.exp_nonneg _
  have hmass : 0 < ∑' j, f j :=
    (Real.exp_pos _).trans_le (hsum.le_tsum 0 fun j _ => hf j)
  have hm₁ : 1 ≤ m₀ := (show 1 ≤ r₀ by omega).trans (le_max_left _ _)
  refine ⟨m₀, 2 * A, c, C * (∑' j, f j), hm₁, by positivity, hc, mul_pos hC hmass, ?_⟩
  intro m hm N hN x
  let r (j : ℕ) := m * 2 ^ j
  let δ (j : ℕ) := (r j : ℝ) ^ (-1 / 10 : ℝ)
  let E (j : ℕ) := {ω | ¬ PowLocalTest μ N x (r j) K A (δ j) ω}
  have hr (j : ℕ) : m ≤ r j := Nat.le_mul_of_pos_right _ (by positivity)
  have hr' (j : ℕ) : r₀ ≤ r j := (le_max_left _ _).trans (hm.trans (hr j))
  have hδ (j : ℕ) : δ j ≤ δ₀ := by
    have hc' : ⌈R⌉₊ ≤ r j := (le_max_right r₀ ⌈R⌉₊).trans (hm.trans (hr j))
    have hc'' : (⌈R⌉₊ : ℝ) ≤ (r j : ℝ) := by exact_mod_cast hc'
    have h := hR _ ((Nat.le_ceil R).trans hc'')
    simpa only [δ, neg_div] using h
  have hrpos (j : ℕ) : (0 : ℝ) < r j := by exact_mod_cast (show 0 < r j by have := hr' j; omega)
  have hprod (j : ℕ) : δ j * r j = (r j : ℝ) ^ (9 / 10 : ℝ) := by
    dsimp only [δ]
    rw [← Real.rpow_add_one (hrpos j).ne']
    norm_num
  have hprod₄ (j : ℕ) : δ j ^ 4 * r j = (r j : ℝ) ^ (3 / 5 : ℝ) := by
    dsimp only [δ]
    rw [← Real.rpow_mul_natCast (hrpos j).le, ← Real.rpow_add_one (hrpos j).ne']
    norm_num
  have hsub : {ω | ¬ ProfileRootRadialGood μ N m (2 * A) x ω} ⊆ ⋃ j, E j := by
    intro ω hω
    by_contra hout
    apply hω
    intro u v
    let s := max (m : ℝ) (‖point u - point x‖ + ‖point v - point x‖)
    obtain ⟨j, hj, hj'⟩ := profileRoot_scale_covers (hm₁.trans hm) (le_max_left _ _ : (m : ℝ) ≤ s)
    have hu : u ∈ stripCompareBox x (r j) := stripCompare_mem_box
      ((le_add_of_nonneg_right (norm_nonneg (point v - point x))).trans ((le_max_right _ _).trans
        hj))
    have hv : v ∈ stripCompareBox x (r j) := stripCompare_mem_box
      ((le_add_of_nonneg_left (norm_nonneg (point u - point x))).trans ((le_max_right _ _).trans
        hj))
    have ht : PowLocalTest μ N x (r j) K A (δ j) ω :=
      not_not.mp (fun h => hout (mem_iUnion.mpr ⟨j, h⟩))
    have hs : 0 ≤ s := (Nat.cast_nonneg m).trans (le_max_left _ _)
    have hpow := Real.rpow_le_rpow (hrpos j).le hj' (show (0 : ℝ) ≤ 9 / 10 by norm_num)
    have he : A * δ j * (r j : ℝ) ≤ 2 * A * s ^ (9 / 10 : ℝ) := by
      rw [mul_assoc, hprod]
      refine (mul_le_mul_of_nonneg_left hpow hA.le).trans ?_
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs, mul_comm (2 : ℝ) A, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (9 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity)) hA.le
    have H := hbounds _ (hr' j) _ le_rfl (hδ j) N hN x ω ht u hu v hv
    refine ⟨H.1.trans he, fun hsu hsv hw => (H.2 hsu hsv ?_).trans he⟩
    rw [mul_assoc, hprod]
    exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hw
  let k := C * Real.exp (-(c * (m : ℝ) ^ (3 / 5 : ℝ)))
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    _ ≤ ∑' j, P (E j) := (measure_mono hsub).trans (measure_iUnion_le E)
    _ ≤ ∑' j, ENNReal.ofReal (k * f j) := by
      apply tsum_le_tsum
      intro j
      refine ((hprob _ (hr' j) _ le_rfl (hδ j) N hN x).2).trans (ENNReal.ofReal_le_ofReal ?_)
      change C * Real.exp (-(c * δ j ^ 4 * (r j : ℝ))) ≤ _
      rw [mul_assoc c, hprod₄, mul_assoc C]
      exact mul_le_mul_of_nonneg_left (profileRoot_dyadic_decay (hm₁.trans hm) hc j) hC.le
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hk (hf j)) (hsum.mul_left k),
        hsum.tsum_mul_left]
      dsimp only [k]
      ring_nf

end FPPCurvature

end
