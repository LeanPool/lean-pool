/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedRationalRay
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLatticeIntegration
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq50 Fixed Cell Weighted Exact Lattice DCT -/

public section
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace C181Broader

/-- Signed native weighted log sums and the independent native grade
cardinality limits, over the same compact convex body and exact grade. -/
theorem eq50_fixed_cell_weighted_exact_lattice_dct {d : ℕ}
    (F : Set (Fin d → ℝ)) (hFc : IsCompact F) (hFv : Convex ℝ F)
    (I : Set (UnitAddTorus (Fin d))) {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    (K : ℕ → Finset (LaurentModes d))
    (hK : ∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade F n)
    (φ : (Fin d → ℝ) → ℝ)
    (hDir : ∀ x ∈ interior F, ∀ k : ℕ → LaurentModes d,
      (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
      Tendsto (fun n => fun i => ((k n) i : ℝ) / (n : ℝ)) atTop (𝓝 x) →
      Tendsto (fun n => eq50FixedCellWeightedPrintedT F I w s n (k n) / (n : ℝ))
        atTop (𝓝 (φ x))) :
    Integrable ((interior F).indicator φ) volume ∧
    Tendsto (fun n : ℕ => (∑ k ∈ K n, eq50FixedCellWeightedPrintedT F I w s n k) /
      (n : ℝ)^(d + 1)) atTop (𝓝 (∫ x, (interior F).indicator φ x ∂volume)) ∧
    Tendsto (fun n : ℕ => ((K n).card : ℝ) / (n : ℝ)^d) atTop (𝓝 (volume.real F)) := by
  let a (n : ℕ) (k : LaurentModes d) := eq50FixedCellWeightedPrintedT F I w s n k / (n : ℝ)
  have Aa (n : ℕ) (hn : 0 < n) (k : LaurentModes d) (hk : k ∈ K n) : ‖a n k‖ ≤ w * s / 2 := by
    have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨lo, hi⟩ := eq50_fixed_cell_weighted_t_linear_bounds I hw hs ((hK n k).mp hk)
    have L : -(w * s / 2) ≤ a n k := by
      apply (le_div_iff₀ np).2
      calc
        _ = -(w * s * (n : ℝ)) / 2 := by ring
        _ ≤ _ := lo
    have U : a n k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hi np.le
    rw [Real.norm_eq_abs, abs_of_nonpos U]
    linarith only [L]
  have Alim (x : Fin d → ℝ) (hx : x ∈ interior F) :
      Tendsto (fun n => a n (fixedCellFloorMode n x)) atTop (𝓝 (φ x)) := by
    exact hDir x hx _ (fixedCell_floor_eventually_mem_grade hx) (fixedCell_floor_slope_tendsto x)
  obtain ⟨hInt, hSum⟩ := fixedCell_lattice_dct F hFc hFv K hK a φ
    (div_nonneg (mul_nonneg hw hs) (by norm_num)) Aa Alim
  refine ⟨hInt, hSum.congr ?_, ?_⟩
  · intro n
    dsimp only [a]
    rw [← Finset.sum_div, div_div, pow_succ (n : ℝ) d, mul_comm (n : ℝ) ((n : ℝ)^d)]
  · obtain ⟨_, hCard⟩ := fixedCell_lattice_dct F hFc hFv K hK
      (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ)) zero_le_one
      (fun _ _ _ _ => by simp) (fun _ _ => tendsto_const_nhds)
    have hMass : (∫ x, (interior F).indicator (fun _ : Fin d → ℝ => (1 : ℝ)) x ∂volume) =
        volume.real F := by
      calc
        _ = ∫ x, F.indicator (fun _ : Fin d → ℝ => (1 : ℝ)) x ∂volume := by
          apply integral_congr_ae
          have aeF : (frontier F)ᶜ ∈ ae (volume : Measure (Fin d → ℝ)) :=
            compl_mem_ae_iff.mpr (hFv.addHaar_frontier volume)
          filter_upwards [aeF] with x hx
          by_cases hxi : x ∈ interior F
          · rw [indicator_of_mem hxi, indicator_of_mem (interior_subset hxi)]
          · have out : x ∉ F := fun h => hx ⟨subset_closure h, hxi⟩
            rw [indicator_of_notMem hxi, indicator_of_notMem out]
        _ = _ := by rw [integral_indicator_const _ hFc.isClosed.measurableSet, smul_eq_mul,
          mul_one]
    rw [← hMass]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hCard

end C181Broader
