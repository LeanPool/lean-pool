/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.PrimeRange
public import LeanPool.OrdinaryChowla.MarkedGraph.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Thresholds for a graph on many large blocks -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Chowla.Lift

private theorem graph_numbers {T V U p : ℝ} (ht : 6400000 ≤ T) (hv : T ^ 5 ≤ V)
    (hu : T ^ 5 ≤ U) (hp : T ^ 5 ≤ exp (p / 16)) :
    128 * (5 * exp (-p / 16)) ≤ (1 / T * (1 / T) / 100) ^ 2 ∧
    4 ≤ (1 / T * (1 / T) / 100) ^ 2 * U ∧
    1 / V ≤ (1 / T * (1 / T) / 100) ^ 2 / 4 := by
  have ht' : 0 < T := by linarith
  have hv' : 0 < V := (pow_pos ht' 5).trans_le hv
  have hu' := mul_le_mul_of_nonneg_right ht (show 0 ≤ T ^ 4 by positivity)
  have h₀ : 0 ≤ T ^ 4 := by positivity
  rw [neg_div, Real.exp_neg]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith only [hu', hp]
  · field_simp
    linarith only [hu', hu, h₀]
  · field_simp
    linarith only [hu', hv, h₀]

theorem scene_thresholds (hb : 0 < b) (k l : ℕ) (hk : 1 ≤ k) (hl : k + 3 ≤ l) :
    ∀ᶠ D in scenes a b B C j,
      128 * (5 * exp (-(log (R D.x)) ^ l / 16)) ≤
        (1 / rate D.x k * (1 / rate D.x k) / 100) ^ 2 ∧
      4 ≤ (1 / rate D.x k * (1 / rate D.x k) / 100) ^ 2 * D.U.card ∧
      1 / rate D.x (k + 2) ≤ (1 / rate D.x k * (1 / rate D.x k) / 100) ^ 2 / 4 := by
  filter_upwards [rate_pow_card hb k 5, (rate_tendsto (k:=k) hk).eventually_ge_atTop 6400000,
    log_rad_tendsto.eventually_ge_atTop 80] with D hu ht hr
  have hr' : 1 ≤ log (R D.x) := by linarith
  apply graph_numbers ht _ hu
  · rw [rate, ← Real.exp_natCast_mul, Real.exp_le_exp]
    push_cast
    have ht' := pow_le_pow_right₀ hr' (show k + 1 ≤ l by omega)
    rw [pow_succ] at ht'
    linarith only [ht', mul_le_mul_of_nonneg_left hr (show 0 ≤ (log (R D.x)) ^ k by
      exact pow_nonneg (zero_le_one.trans hr') _)]
  · exact (rate_nat_pow (by norm_num; linarith) (zero_le_one.trans hr') k).trans
      (rate_mono hr' (by omega))

theorem graph_mono {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
    {f : ι → Word} {δ δ' : ℝ} (h : Graph E z f D.U D.X D.h D.Q δ)
    (hle : δ' ≤ δ) : Graph E z f D.U D.X D.h D.Q δ' := by
  refine ⟨h.positions, h.balanced, ?_, h.off, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
      (show 0 ≤ MarkedGraph.height D.X D.h by
        unfold MarkedGraph.height MarkedGraph.position
        positivity)) (sq_nonneg _)).trans h.dense
  · intro i l p q he
    exact (mul_le_mul_of_nonneg_right hle (show 0 ≤ MarkedGraph.width D.h D.Q by
      unfold MarkedGraph.width
      positivity)).trans (h.large he)

end Chowla.Terminal
