/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import Mathlib.Topology.Algebra.Order.Field
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale comparisons for the trim error and the geodesic box. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP Filter Set
open scoped NNReal Topology

theorem sc_central_trim_error_small (c : ℕ → ScStripFrame)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    {q ρ : ℝ} (hq : 0 < q) (hρ : 0 < ρ)
    (hQ : ∀ j, q * ((c j).n : ℝ) ^ ρ ≤ (c j).Q) {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ j in atTop, C * Real.log (2 + (c j).n) ^ 2 / (c j).Q ≤ η := by
  let a := η * q / (C * 3 ^ ρ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hnR : Tendsto (fun j => ((c j).n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hplus : Tendsto (fun j => 2 + ((c j).n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) hnR
  filter_upwards [hplus.eventually ((isLittleO_log_rpow_rpow_atTop 2 hρ).def ha)] with j hj
  change ‖Real.log (2 + ((c j).n : ℝ)) ^ (2 : ℝ)‖ ≤ a * ‖(2 + ((c j).n : ℝ)) ^ ρ‖ at hj
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)] at hj
  have hn₁ : (1 : ℝ) ≤ (c j).n := by exact_mod_cast (c j).hn
  have hpow : (2 + ((c j).n : ℝ)) ^ ρ ≤ 3 ^ ρ * ((c j).n : ℝ) ^ ρ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hρ.le
  have hh := hj.trans (mul_le_mul_of_nonneg_left hpow ha.le)
  have hac : C * a * 3 ^ ρ = η * q := by dsimp only [a]; field_simp
  rw [div_le_iff₀ (c j).hQ]
  calc
    _ ≤ C * (a * (3 ^ ρ * ((c j).n : ℝ) ^ ρ)) := mul_le_mul_of_nonneg_left hh hC.le
    _ = η * (q * ((c j).n : ℝ) ^ ρ) := by rw [← mul_assoc C a, ← mul_assoc, hac, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hQ j) hη.le

theorem sc_central_exists_long_chord {ρ h C η : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (hη : 0 < η) : ∃ k : ℕ, 0 < k ∧ 1 < (k : ℝ) * h ∧
      C * ((k : ℝ) * h) ^ (1 - ρ / 2) < (k : ℝ) * η := by
  have hlim := (tendsto_rpow_neg_atTop (half_pos hρ)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hh)
  have hsmall : Tendsto (fun k : ℕ => C * h * ((k : ℝ) * h) ^ (-(ρ / 2))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hlim.const_mul (C * h)
  have hlong : ∀ᶠ k : ℕ in atTop, 1 < (k : ℝ) * h :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hh).eventually_gt_atTop 1
  obtain ⟨k, hk, hkh, hkη⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hlong.and (hsmall.eventually_lt_const hη))).exists
  have hp : 0 < (k : ℝ) * h := zero_lt_one.trans hkh
  have he : ((k : ℝ) * h) ^ (1 - ρ / 2) = ((k : ℝ) * h) * ((k : ℝ) * h) ^ (-(ρ / 2)) := by
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
  refine ⟨k, hk, hkh, ?_⟩
  rw [he, show C * (((k : ℝ) * h) * ((k : ℝ) * h) ^ (-(ρ / 2))) =
    (k : ℝ) * (C * h * ((k : ℝ) * h) ^ (-(ρ / 2))) by ring]
  exact mul_lt_mul_of_pos_left hkη (Nat.cast_pos.mpr hk)

theorem sc_central_walk_cost_le_linear (b : ScStripFrame) (μ : PtNorm 1)
    (s : ℕ) {cost H R : ℝ} (ht : |b.t| ≤ 2) (hR : 0 ≤ R)
    (hs : (s : ℝ) ≤ H * b.n) (hQ : b.Q ≤ b.n)
    (hp : |b.secant μ| ≤ μ.val (pt2 0 1))
    (hcost : b.reduced μ 0 (vtx s ⌊b.t * s⌋) cost ≤ R) :
    cost ≤ (H * (slopeCost μ 0 + 2 * μ.val (pt2 0 1)) + μ.val (pt2 0 1) + R) * b.n := by
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  have hn : (1 : ℝ) ≤ b.n := by exact_mod_cast b.hn
  have hbase : slopeCost μ b.t ≤ slopeCost μ 0 + 2 * V := by
    have hh := (le_abs_self _).trans (abs_slopeCost_sub_le μ b.t 0)
    rw [sub_zero] at hh
    linarith only [hh, mul_le_mul_of_nonneg_left ht hV]
  have hsc : 0 ≤ slopeCost μ 0 + 2 * V := by dsimp [slopeCost, V]; positivity
  have h₁ := (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg s)).trans
    (mul_le_mul_of_nonneg_right hs hsc)
  have h₂ : b.secant μ * ((⌊b.t * s⌋ : ℝ) - b.t * s) ≤ V := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← mul_one V]
    exact mul_le_mul hp (sc_tight_round_dist _) (abs_nonneg _) hV
  rw [ScStripFrame.reduced, div_le_iff₀ b.hQ, sub_zero] at hcost
  change cost - ((s : ℝ) * slopeCost μ b.t +
    b.secant μ * ((⌊b.t * s⌋ : ℝ) - b.t * s)) ≤ R * b.Q at hcost
  nlinarith only [hcost, h₁, h₂, mul_le_mul_of_nonneg_left hQ hR,
    mul_le_mul_of_nonneg_left hn hV]

theorem sc_central_support_box {v o : Vertex 1} (γ : (latticeGraph 1).Walk 0 v)
    {n : ℕ} (hγ : γ.length ≤ n ^ 2)
    (ho₁ : |(o.1 : ℝ)| ≤ (n : ℝ) ^ 2) (ho₂ : |(o.2 0 : ℝ)| ≤ (n : ℝ) ^ 2)
    (q : Vertex 1) (hq : q ∈ γ.support) :
    |((q - o).1 : ℝ)| ≤ (2 + (n : ℝ)) ^ 3 ∧ |((q - o).2 0 : ℝ)| ≤ (2 + (n : ℝ)) ^ 3 := by
  have hnorm := norm_point_sub_le_length_of_mem γ hq
  rw [point_zero, sub_zero] at hnorm
  have hlen : (γ.length : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hγ
  have h₁ := WithLp.norm_fst_le ℝ (point q)
  have h₂ := (PiLp.norm_apply_le (point q).snd 0).trans (WithLp.norm_snd_le ℝ (point q))
  simp only [point_fst, point_snd, transversePoint_apply, Real.norm_eq_abs] at h₁ h₂
  have hpow : 2 * (n : ℝ) ^ 2 ≤ (2 + (n : ℝ)) ^ 3 := by
    nlinarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), sq_nonneg (n : ℝ),
      pow_nonneg ((Nat.cast_nonneg n : (0 : ℝ) ≤ n)) 3]
  change |((q.1 - o.1 : ℤ) : ℝ)| ≤ _ ∧ |((q.2 0 - o.2 0 : ℤ) : ℝ)| ≤ _
  rw [Int.cast_sub, Int.cast_sub]
  exact ⟨((abs_sub _ _).trans (add_le_add (h₁.trans (hnorm.trans hlen)) ho₁)).trans (by linarith),
    ((abs_sub _ _).trans (add_le_add (h₂.trans (hnorm.trans hlen)) ho₂)).trans (by linarith)⟩

end FPPLattice
