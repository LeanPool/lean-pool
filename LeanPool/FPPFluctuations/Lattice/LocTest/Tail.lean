/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.LocTest.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Finite union bounds on a test ball and absorption of the polynomial counting factors. -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

theorem locTest_measure_bad_vertices_le (P : Measure (Config 1)) (p : Vertex 1) {R : ℝ}
    (hR : 1 ≤ R) (Bad : Vertex 1 → Set (Config 1)) {k : ℝ≥0∞}
    (h : ∀ x, ‖point x - point p‖ ≤ 2 * R → P (Bad x) ≤ k) :
    P {ω | ∃ x : Vertex 1, ‖point x - point p‖ ≤ 2 * R ∧ ω ∈ Bad x} ≤
      ENNReal.ofReal ((7 * R) ^ 2) * k := by
  classical
  let V := stripCompareBox p ⌈2 * R⌉₊
  let E (x : Vertex 1) : Set (Config 1) :=
    {ω | ‖point x - point p‖ ≤ 2 * R ∧ ω ∈ Bad x}
  have hE (x : Vertex 1) : P (E x) ≤ k := by
    by_cases hx : ‖point x - point p‖ ≤ 2 * R
    · simpa only [E, hx, true_and, ofPred_mem_eq] using h x hx
    · simp [E, hx]
  have hsub : {ω | ∃ x : Vertex 1, ‖point x - point p‖ ≤ 2 * R ∧ ω ∈ Bad x} ⊆
      ⋃ x ∈ V, E x := by
    rintro ω ⟨x, hx, hw⟩
    exact mem_iUnion₂.mpr ⟨x, stripCompare_mem_box (hx.trans (Nat.le_ceil _)), hx, hw⟩
  have hc := stripCompare_card_box_le p ⌈2 * R⌉₊
  have hcard : (V.card : ℝ) ≤ (7 * R) ^ 2 := by
    have hc' : (V.card : ℝ) ≤ (2 * (⌈2 * R⌉₊ : ℝ) + 1) ^ 2 := by exact_mod_cast hc
    have hr := Nat.ceil_lt_add_one (show 0 ≤ 2 * R by linarith)
    refine hc'.trans ?_
    gcongr
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _x ∈ V, k := Finset.sum_le_sum fun x _ => hE x
    _ = (V.card : ℝ≥0∞) * k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((7 * R) ^ 2) * k := by
      rw [← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard) k

theorem locTest_measure_bad_pairs_le (P : Measure (Config 1)) (p : Vertex 1) {R : ℝ}
    (hR : 1 ≤ R) (Bad : Vertex 1 → Vertex 1 → Set (Config 1)) {k : ℝ≥0∞}
    (h : ∀ x y, ‖point x - point p‖ ≤ 2 * R → ‖point y - point p‖ ≤ 2 * R →
      P (Bad x y) ≤ k) :
    P {ω | ∃ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R ∧
        ‖point y - point p‖ ≤ 2 * R ∧ ω ∈ Bad x y} ≤ ENNReal.ofReal ((7 * R) ^ 4) * k := by
  have hb := locTest_measure_bad_vertices_le P p hR
    (fun x => {ω | ∃ y : Vertex 1, ‖point y - point p‖ ≤ 2 * R ∧ ω ∈ Bad x y})
    (fun x hx => locTest_measure_bad_vertices_le P p hR (Bad x) (fun y hy => h x y hx hy))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add] at hb
  refine (measure_mono ?_).trans hb
  rintro ω ⟨x, y, hx, hy, hw⟩
  exact ⟨x, hx, y, hy, hw⟩

theorem locTest_eventually_power_mul_exp_le {q c : ℝ} (hq : 0 < q) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ R : ℝ in atTop, R ^ k * Real.exp (-(c * R ^ q)) ≤ 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / q) c hc).comp
    (tendsto_rpow_atTop hq)
  have he := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [he, eventually_ge_atTop (0 : ℝ)] with R hR hR₀
  change (R ^ q) ^ ((k : ℝ) / q) * Real.exp (-c * R ^ q) < 1 at hR
  rw [← Real.rpow_mul hR₀, mul_div_cancel₀ _ hq.ne', Real.rpow_natCast] at hR
  simpa only [neg_mul] using hR.le

end FPPLattice
