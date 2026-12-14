/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Grid
import LeanPool.FPPFluctuations.Lattice.BK
import Mathlib.Tactic.Linarith

/-! The finite grid uses only bounded thresholds (pl:961–963). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory Set
open scoped NNReal ENNReal

theorem upperLower_grid_measure {ρ c₁ C₀ d : ℝ} (hρ : 0 < ρ) (hc₁ : 0 < c₁)
    (hC₀ : 0 < C₀) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧
      ∀ {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)}
        [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) {m : ℕ} (_hm : (m : ℝ) ≤ C₀ * k)
        {x : ℝ} (_hx : 0 < x) (W : Fin m → ℝ → Set (Finset (Edge 1) × ℝ)),
        (∀ i u, d / (4 * C₀ * k) ≤ u → u ≤ d + d / (4 * C₀ * k) →
          P (witnessEvent (W i u)) ≤ ENNReal.ofReal (Real.exp (-(c₁ * x *
            min ((k : ℝ) ^ ρ * u) (Real.sqrt ((k : ℝ) ^ ρ * u)))))) →
        P (scLargeLowerGridEvent k C₀ d W) ≤
          ENNReal.ofReal (Ck * Real.exp (-(c * (k : ℝ) ^ (ρ / 2) * x))) := by
  classical
  obtain ⟨c, hc, h⟩ := scLargeLower_grid_measure hρ hc₁ hC₀ hd
  refine ⟨c, hc, fun k hk => ?_⟩
  obtain ⟨Ck, hCk, hgrid⟩ := h k hk
  refine ⟨Ck, hCk, fun {F} _ {P} _ hP {m} hm {x} hx W ht => ?_⟩
  let L := 4 * C₀ * (k : ℝ)
  let a := d / L
  let W' (i : Fin m) (u : ℝ) := if u ≤ d + a then W i u else ∅
  have ha : 0 < a := div_pos hd (by dsimp [L]; positivity)
  have heq : scLargeLowerGridEvent k C₀ d W = scLargeLowerGridEvent k C₀ d W' := by
    unfold scLargeLowerGridEvent
    apply iUnion_congr
    intro S
    apply iUnion_congr
    intro j
    have hj (i : Fin m) : (j i : ℝ) * a ≤ d + a := by
      have hh : (j i : ℝ) ≤ (⌈L⌉₊ : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (j i).isLt
      have hh' : (⌈L⌉₊ : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one (by dsimp [L]; positivity)).le
      calc
        _ ≤ (L + 1) * a := mul_le_mul_of_nonneg_right (hh.trans hh') ha.le
        _ = _ := by
          rw [add_mul, one_mul, show L * a = d by
            exact mul_div_cancel₀ _ (show L ≠ 0 by dsimp [L]; positivity)]
    simp only [W', show ∀ i, (j i : ℝ) * (d / (4 * C₀ * k)) ≤ d + a from hj, ite_true]
  rw [heq]
  refine hgrid hP hm hx W' fun i u hu => ?_
  by_cases hu' : u ≤ d + a
  · simpa only [W', ite_eq_left hu'] using ht i u hu hu'
  · simp [W', hu', witnessEvent]

end FPPCurvature
