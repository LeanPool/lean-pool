/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic transverse width bounds

The Lipschitz bound in the slope chart controls the two one-sided secants and
bounds the width from below. Testing the amplitude-dependent scale at
`z * √w` bounds the width from above.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem scWidth_vertical_pos (μ : PtNorm 1) : 0 < μ.val (pt2 0 1) := by
  refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ?_)
  intro h
  have hz := congrArg (fun p : Pt 1 => p.snd (0 : Fin 1)) (μ.property _ h)
  change (1 : ℝ) = 0 at hz
  exact one_ne_zero hz

private theorem scWidth_abs_secant_add_le (μ : PtNorm 1) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    |symmSecant μ t u| + secondDiff μ t u / u ≤ μ.val (pt2 0 1) := by
  have hp := (le_abs_self (slopeCost μ (t + u) - slopeCost μ t)).trans
    (abs_slopeCost_sub_le μ (t + u) t)
  have hm := (le_abs_self (slopeCost μ (t - u) - slopeCost μ t)).trans
    (abs_slopeCost_sub_le μ (t - u) t)
  rw [add_sub_cancel_left, abs_of_pos hu] at hp
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hu] at hm
  have hplus : symmSecant μ t u + secondDiff μ t u / u =
      (slopeCost μ (t + u) - slopeCost μ t) / u := by
    unfold symmSecant secondDiff
    field_simp
    ring
  have hminus : -symmSecant μ t u + secondDiff μ t u / u =
      (slopeCost μ (t - u) - slopeCost μ t) / u := by
    unfold symmSecant secondDiff
    field_simp
    ring
  rw [← le_sub_iff_add_le, abs_le]
  -- Use the positive and negative signed bounds on the symmetric secant.
  constructor
  · have h := (div_le_iff₀ hu).mpr hm
    rw [← hminus] at h
    linarith only [h]
  · have h := (div_le_iff₀ hu).mpr hp
    rw [← hplus] at h
    linarith only [h]

theorem scWidth_bounds (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (z t : ℝ), 1 ≤ n → 1 ≤ z → |t| ≤ 4 →
      c * z ^ 2 * (n : ℝ) ^ ρ ≤ envelopeB μ ρ z n t ∧
      c * envelopeB μ ρ z n t ≤ scWidth μ n t (envelopeB μ ρ z n t) ∧
      z ^ 2 * scWidth μ n t (envelopeB μ ρ z n t) ≤ envelopeB μ ρ z n t ^ 2 ∧
      |symmSecant μ t (scWidth μ n t (envelopeB μ ρ z n t) / n)| +
          envelopeB μ ρ z n t / scWidth μ n t (envelopeB μ ρ z n t) ≤ μ.val (pt2 0 1) := by
  obtain ⟨c₀, _, hc₀, _, henv⟩ := envelopeB_bounds μ hρ hρ'
  let L := μ.val (pt2 0 1)
  have hL : 0 < L := scWidth_vertical_pos μ
  refine ⟨min c₀ L⁻¹, lt_min hc₀ (inv_pos.mpr hL), ?_⟩
  intro n z t hn hz ht
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hz₀ := zero_lt_one.trans_le hz
  let Q := envelopeB μ ρ z n t
  let w := scWidth μ n t Q
  have hlower : c₀ * z ^ 2 * (n : ℝ) ^ ρ ≤ Q := (henv t ht z n hz hn₁).1
  have hnρ := Real.rpow_pos_of_pos hn₀ ρ
  have hQ : 0 < Q := (mul_pos (mul_pos hc₀ (sq_pos_of_pos hz₀)) hnρ).trans_le hlower
  obtain ⟨hw, heq⟩ := scWidth_spec μ hn₀ hQ t
  have hw₀ : 0 < w := hw
  have hu := div_pos hw₀ hn₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg z)) hnρ.le).trans hlower
  · have hd := secondDiff_le_mul_abs μ t (w / n)
    rw [abs_of_pos hu] at hd
    have hQw : Q ≤ L * w := calc
      Q = n * secondDiff μ t (w / n) := heq.symm
      _ ≤ n * (L * (w / n)) := mul_le_mul_of_nonneg_left hd hn₀.le
      _ = L * w := by field_simp
    calc
      min c₀ L⁻¹ * Q ≤ L⁻¹ * Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hQ.le
      _ = Q / L := by rw [div_eq_inv_mul]
      _ ≤ w := (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hQw)
  · let R := z * Real.sqrt w
    have hR : 0 < R := mul_pos hz₀ (Real.sqrt_pos_of_pos hw₀)
    have hRsq : R ^ 2 = z ^ 2 * w := by
      dsimp only [R]
      rw [mul_pow, Real.sq_sqrt hw₀.le]
    have harg : R ^ 2 / (z ^ 2 * n) = w / n := by
      rw [hRsq, mul_div_mul_left _ _ (pow_ne_zero _ hz₀.ne')]
    have hRQ : R ≤ Q := by
      by_contra! hlt
      have htest := le_scaleRA_of_mul_secondDiff_le μ hz₀ hn₀ t hR (by
        rw [harg, heq]
        exact hlt.le)
      exact hlt.not_ge (htest.trans (scaleRA_le_envelopeB μ hρ hz₀ hn₁ t))
    rw [← hRsq]
    exact pow_le_pow_left₀ hR.le hRQ 2
  · have hratio : secondDiff μ t (w / n) / (w / n) = Q / w := by
      rw [div_div_eq_mul_div, mul_comm _ (n : ℝ), heq]
    rw [← hratio]
    exact scWidth_abs_secant_add_le μ t hu

end FPPLattice

end
