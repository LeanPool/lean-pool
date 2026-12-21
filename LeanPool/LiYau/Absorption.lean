/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.Monotonicity.Lemmas

/-!
# Proposition `smoothing-poisson`, Step 2: the absorption argument (paper, Section 6.4,
  `sec:rev-iii`)

For `N` an a.e. bound of `(ρ - d(o,z)) F(z)` on `B(o,ρ)`, the local estimate on the balls
`B(w, r_w/2)`, `r_w = ρ - d(o,w)` (obtained in the paper from Lemma `rev-cut`, the product rule
and Lemma `rev-resolvent`), gives the bound `(3/2)(A + βN)`, by a countable covering. If
`(3/2)β < 1`, iterating from any finite initial bound gives `(3/2)A/(1 - (3/2)β)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function

namespace LiYau

/-- One step: the local estimates give the bound `(3/2)(A + βN)`. -/
theorem absorption_step {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [TopologicalSpace.SeparableSpace X] {μ : Measure X} {o : X} {ρ A β : ℝ}
    {F : X → ℝ} (hF : ∀ z, 0 ≤ F z) {N : ℝ}
    (hloc : ∀ w ∈ ball o ρ, ∀ᵐ z ∂μ, z ∈ ball w ((ρ - dist o w) / 2) →
      (ρ - dist o w) * F z ≤ A + β * N)
    (_hAN : 0 ≤ A + β * N) :
    ∀ᵐ z ∂μ, z ∈ ball o ρ → (ρ - dist o z) * F z ≤ 3 / 2 * (A + β * N) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have := hDc.to_subtype
  have hw : ∀ w : D, ∀ᵐ z ∂μ, (w : X) ∈ ball o ρ →
      z ∈ ball (w : X) ((ρ - dist o w) / 2) → (ρ - dist o w) * F z ≤ A + β * N := by
    intro w
    by_cases hwB : (w : X) ∈ ball o ρ
    · filter_upwards [hloc w hwB] with z hz _ hz'; exact hz hz'
    · exact ae_of_all _ fun z h => absurd h hwB
  filter_upwards [ae_all_iff.2 hw] with z hz hzB
  have he : 0 < ρ - dist o z := by rw [mem_ball, dist_comm] at hzB; linarith
  obtain ⟨w, hwD, hzw⟩ := hDd.exists_dist_lt z (show 0 < (ρ - dist o z) / 3 by linarith)
  have h1 := dist_triangle o z w
  have hwB : w ∈ ball o ρ := by rw [mem_ball, dist_comm]; linarith
  have hzw' : z ∈ ball w ((ρ - dist o w) / 2) := by rw [mem_ball]; linarith
  have hb := hz ⟨w, hwD⟩ hwB hzw'
  have hFz := hF z
  have h2 : ρ - dist o z ≤ 3 / 2 * (ρ - dist o w) := by linarith
  calc (ρ - dist o z) * F z ≤ 3 / 2 * (ρ - dist o w) * F z := mul_le_mul_of_nonneg_right h2 hFz
    _ = 3 / 2 * ((ρ - dist o w) * F z) := by ring
    _ ≤ 3 / 2 * (A + β * N) := mul_le_mul_of_nonneg_left hb (by norm_num)

/-- **Absorption**: if every a.e. bound `N ≥ 0` of `(ρ - d(o,·))F` on `B(o,ρ)` gives the local
estimates with `A + βN`, `(3/2)β < 1`, and some finite bound exists, then
`(ρ - d(o,z)) F(z) ≤ (3/2)A/(1 - (3/2)β)` for a.e. `z ∈ B(o,ρ)`. -/
theorem absorption {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [TopologicalSpace.SeparableSpace X] {μ : Measure X} {o : X} {ρ A β : ℝ}
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hβ1 : 3 / 2 * β < 1) {F : X → ℝ} (hF : ∀ z, 0 ≤ F z)
    (hstep : ∀ N : ℝ, 0 ≤ N → (∀ᵐ z ∂μ, z ∈ ball o ρ → (ρ - dist o z) * F z ≤ N) →
      ∀ w ∈ ball o ρ, ∀ᵐ z ∂μ, z ∈ ball w ((ρ - dist o w) / 2) →
        (ρ - dist o w) * F z ≤ A + β * N)
    {N0 : ℝ} (hN0 : ∀ᵐ z ∂μ, z ∈ ball o ρ → (ρ - dist o z) * F z ≤ N0) :
    ∀ᵐ z ∂μ, z ∈ ball o ρ → (ρ - dist o z) * F z ≤ 3 / 2 * A / (1 - 3 / 2 * β) := by
  set c := 3 / 2 * β with hc
  have hc0 : 0 ≤ c := by positivity
  have h1c : 0 < 1 - c := by linarith
  set L := 3 / 2 * A / (1 - c) with hL
  have hL0 : 0 ≤ L := by positivity
  have hLeq : 3 / 2 * A + c * L = L := by rw [hL]; field_simp; ring
  set N1 := max N0 L with hN1
  set N : ℕ → ℝ := fun k => L + c ^ k * (N1 - L) with hN
  have hNL : ∀ k, L ≤ N k := fun k => by
    have hDifference : 0 ≤ N1 - L := by
      rw [hN1]
      exact sub_nonneg.mpr (le_max_right N0 L)
    have : 0 ≤ c ^ k * (N1 - L) := mul_nonneg (pow_nonneg hc0 k) hDifference
    simp only [hN]; linarith
  have hvalid : ∀ k, ∀ᵐ z ∂μ, z ∈ ball o ρ → (ρ - dist o z) * F z ≤ N k := by
    intro k
    induction k with
    | zero =>
      filter_upwards [hN0] with z hz hzB
      simp only [hN, pow_zero, one_mul, add_sub_cancel]
      exact (hz hzB).trans (le_max_left _ _)
    | succ k ih =>
      have hNk0 : 0 ≤ N k := hL0.trans (hNL k)
      have h := absorption_step (μ := μ) hF (hstep (N k) hNk0 ih) (by positivity)
      filter_upwards [h] with z hz hzB
      refine (hz hzB).trans (le_of_eq ?_)
      simp only [hN, pow_succ]
      have : 3 / 2 * (A + β * (L + c ^ k * (N1 - L))) =
          3 / 2 * A + c * L + c ^ k * c * (N1 - L) := by rw [hc]; ring
      rw [this, hLeq]
  have hlim : Tendsto N atTop (𝓝 L) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 (by linarith)).mul_const
      (N1 - L)).const_add L
    simpa [hN] using h
  filter_upwards [ae_all_iff.2 hvalid] with z hz hzB
  exact ge_of_tendsto' hlim fun k => hz k hzB

end LiYau
