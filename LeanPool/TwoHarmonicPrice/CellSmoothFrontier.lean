/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellPositivePulse

/-! # Both native BVP moments attain the atomic small-mass limits together -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ContDiff

namespace C201.AppendixB.SmoothCell

/-- At each fixed positive mass this supplies one smooth positive periodic
density and both actual solutions to any requested response tolerance. -/
theorem exists_smooth_cell_two_mode_approximation {L m u e : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hu : 0 ≤ u) (he : 0 < e) :
    ∃ ρ : ℝ → ℝ,
      ∃ f p : ℕ → ℝ → ℂ,
        ContDiff ℝ ∞ ρ ∧
          Periodic ρ L ∧
            (∀ t, 0 < ρ t) ∧
              (∫ t in 0..L, ρ t) = L ∧
                ∀ n,
                  n = 1 ∨ n = 2 →
                    CellEnergy.Solves m (Cell.drift m L u) ρ (fun t ↦ ρ t • Cell.phase n t) L
                        (f n) (p n) ∧
                      f n L = Cell.phase n L * f n 0 ∧
                        p n L = Cell.phase n L * p n 0 ∧
                          ‖observable n L ρ (f n) - Cell.atomicResponse n m L u‖ < e := by
  obtain ⟨δ, r, ρ, hδ, hδ0, hr0, hreg, hρr, hmass⟩ := exists_smooth_positive_cell_family hL
  have hx (n : ℕ) :=
    positive_shrinking_cell_response n hm hL hu hδ hδ0 hr0 (fun k ↦ (hreg k).1.continuous)
      (fun k t _ ↦ (hreg k).2.2 t) hρr hmass
  choose f p hfp hf using hx
  have hb (n : ℕ) :
    ∀ᶠ k in atTop, ‖observable n L (ρ k) (f n k) - Cell.atomicResponse n m L u‖ < e := by
    exact
      (Metric.tendsto_nhds.mp (hf n) e he).mono (fun k hk ↦ by simpa [dist_eq_norm] using hk)
  obtain ⟨k, hk1, hk2⟩ := (hb 1).and (hb 2) |>.exists
  refine
    ⟨ρ k, fun n ↦ f n k, fun n ↦ p n k, (hreg k).1, (hreg k).2.1, (hreg k).2.2, hmass k, ?_⟩
  intro n hn
  have hh := hfp n k
  refine ⟨by simpa using hh.1, hh.2.1, hh.2.2, ?_⟩
  rcases hn with rfl | rfl
  · exact hk1
  · exact hk2

/-- A diagonal of the genuine smooth cells gives both normalized deficits and
the exact source energy simultaneously for every positive mass sequence. -/
theorem smooth_cells_frontier_diagonal {L u : ℝ} (hL : 0 < L) (hu : 0 ≤ u) {m : ℕ → ℝ}
    (hm : ∀ k, 0 < m k) (hm0 : Tendsto m atTop (𝓝 0)) :
    ∃ ρ : ℕ → ℝ → ℝ,
      ∃ f p : ℕ → ℕ → ℝ → ℂ,
        (∀ k,
            ContDiff ℝ ∞ (ρ k) ∧
              Periodic (ρ k) L ∧
                (∀ t, 0 < ρ k t) ∧
                  (∫ t in 0..L, ρ k t) = L ∧
                    (Cell.drift (m k) L u) ^ 2 / (m k) ^ 2 = frontierEnergy L u) ∧
          ∀ n,
            n = 1 ∨ n = 2 →
              (∀ k,
                  CellEnergy.Solves (m k) (Cell.drift (m k) L u) (ρ k)
                      (fun t ↦ ρ k t • Cell.phase n t) L (f k n) (p k n) ∧
                    f k n L = Cell.phase n L * f k n 0 ∧ p k n L = Cell.phase n L * p k n 0) ∧
                Tendsto (fun k ↦ (1 - (observable n L (ρ k) (f k n)).re) / m k) atTop
                  (𝓝 (frontierMoment n L u)) := by
  have hx (k : ℕ) :=
    exists_smooth_cell_two_mode_approximation hL (hm k) hu (e := (m k) ^ 2)
      (by have := hm k; positivity)
  choose ρ f p hρ hper hpos hmass hfp using hx
  refine
    ⟨ρ, f, p, fun k ↦
      ⟨hρ k, hper k, hpos k, hmass k, (Cell.atomic_normalized_energy (hm k).ne' hL.ne').2⟩,
      ?_⟩
  intro n hn
  refine ⟨fun k ↦ ⟨(hfp k n hn).1, (hfp k n hn).2.1, (hfp k n hn).2.2.1⟩, ?_⟩
  have hatom :=
    Cell.atomic_normalized_deficit_tendsto n (ell := L) hu hm0 (Eventually.of_forall hm)
  have herror :
    Tendsto
      (fun k ↦
        (1 - (observable n L (ρ k) (f k n)).re) / m k -
          (1 - (Cell.atomicResponse n (m k) L u).re) / m k)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hm0
    rw [← sub_div,
      show
        1 - (observable n L (ρ k) (f k n)).re - (1 - (Cell.atomicResponse n (m k) L u).re) =
          -(observable n L (ρ k) (f k n) - Cell.atomicResponse n (m k) L u).re
        by simp,
      norm_div, norm_neg, Real.norm_of_nonneg (hm k).le]
    apply (div_le_iff₀ (hm k)).mpr
    have h :=
      (Complex.abs_re_le_norm
            (observable n L (ρ k) (f k n) - Cell.atomicResponse n (m k) L u)).trans
        (hfp k n hn).2.2.2.le
    simpa only [Real.norm_eq_abs, pow_two] using h
  simpa only [zero_add, sub_add_cancel] using herror.add hatom

end C201.AppendixB.SmoothCell
