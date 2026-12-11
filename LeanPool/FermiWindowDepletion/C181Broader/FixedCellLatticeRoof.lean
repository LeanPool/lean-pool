/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellDirectionalLimit
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellGramGrade
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellLatticeIntegration
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellDirectionalRay
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellGramGrade
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Lattice Roof -/

@[expose] public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace C181Broader

-- Use the ordinary default heartbeat budget.
/-- On the actual compact convex momentum body, the negative interior
directional log norm has an integrable zero extension. The exact grade
sum over nF converges to its integral after division by n^(d+1).
This is internal to the fixed-cell norm problem, prior to determinant
normalization, positivity, or a continuum claim. -/
theorem fixedCell_printed_lattice_roof_average {d : ℕ}
    {F : Set (Fin d → ℝ)} {E : Set (UnitAddTorus (Fin d))}
    (cF : Convex ℝ F) (hF : IsCompact F) (hE : IsCompact E) (Ene : E.Nonempty)
    {C : ℝ} (hC : 0 ≤ C)
    (hAll : ∀ n > 0, ∀ k ∈ fixedCellLaurentGrade F n,
      0 < sInf (fixedCellMonicSupValues F E n k) ∧
      -C * (n : ℝ) ≤ fixedCellPrintedT F E n k ∧ fixedCellPrintedT F E n k ≤ 0) :
    ∃ (K : ℕ → Finset (LaurentModes d)) (roof : (Fin d → ℝ) → ℝ),
      (∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade F n) ∧
      Integrable roof volume ∧ (∀ x, roof x ∈ Icc 0 C) ∧
      (∀ x ∉ interior F, roof x = 0) ∧
      (∀ x ∈ interior F, ∀ k : ℕ → LaurentModes d,
        (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
        Tendsto (fun n => fixedCellRaySlope n (k n)) atTop (𝓝 x) →
        Tendsto (fun n => -(fixedCellPrintedT F E n (k n) / (n : ℝ))) atTop (𝓝 (roof x))) ∧
      Tendsto (fun n : ℕ => -(∑ k ∈ K n, fixedCellPrintedT F E n k) / ((n : ℝ)^(d + 1)))
        atTop (𝓝 (∫ x, roof x ∂volume)) := by
  classical
  have ex (n : ℕ) : ∃ K : Finset (LaurentModes d), ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n := by
    obtain ⟨K, _, hk, _⟩ := fixedCell_exact_grade_enumeration (n := n) F hF
    exact ⟨K, hk⟩
  choose K hK using ex
  have est (x : Fin d → ℝ) (hx : x ∈ interior F) :
      ∃ y ∈ Icc (0 : ℝ) C, ∀ k : ℕ → LaurentModes d,
        (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
        Tendsto (fun n => fixedCellRaySlope n (k n)) atTop (𝓝 x) →
        Tendsto (fun n => -(fixedCellPrintedT F E n (k n) / (n : ℝ))) atTop (𝓝 y) := by
    obtain ⟨L, ⟨Lbd, Lt⟩, _⟩ := fixedCell_printed_unique_interior_directional_limit cF hE Ene hC
      hAll hx (fun n => fixedCellFloorMode n x) (fixedCell_floor_eventually_mem_grade hx)
      (fixedCell_floor_slope_tendsto x)
    exact ⟨-L, ⟨neg_nonneg.mpr Lbd.2, neg_le.mp Lbd.1⟩,
      fun k hk kc => (Lt k hk kc).neg⟩
  let roof (x : Fin d → ℝ) : ℝ := if hx : x ∈ interior F then Classical.choose (est x hx) else 0
  have rb (x : Fin d → ℝ) : roof x ∈ Icc (0 : ℝ) C := by
    by_cases hx : x ∈ interior F
    · simpa only [roof, dite_eq_left hx] using (Classical.choose_spec (est x hx)).1
    · simp [roof, hx, hC]
  have ro (x : Fin d → ℝ) (hx : x ∉ interior F) : roof x = 0 := by simp [roof, hx]
  have rDir (x : Fin d → ℝ) (hx : x ∈ interior F) (k : ℕ → LaurentModes d)
      (hk : ∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n)
      (kc : Tendsto (fun n => fixedCellRaySlope n (k n)) atTop (𝓝 x)) :
      Tendsto (fun n => -(fixedCellPrintedT F E n (k n) / (n : ℝ))) atTop (𝓝 (roof x)) := by
    simpa only [roof, dite_eq_left hx] using (Classical.choose_spec (est x hx)).2 k hk kc
  let a (n : ℕ) (k : LaurentModes d) := -(fixedCellPrintedT F E n k / (n : ℝ))
  have aBound (n : ℕ) (hn : 0 < n) (k : LaurentModes d) (hk : k ∈ K n) : ‖a n k‖ ≤ C := by
    obtain ⟨_, hlo, hhi⟩ := hAll n hn k ((hK n k).mp hk)
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    change ‖-(fixedCellPrintedT F E n k / (n : ℝ))‖ ≤ C
    have nonneg := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hhi hn'.le)
    rw [Real.norm_eq_abs, abs_of_nonneg nonneg]
    have bound := (le_div_iff₀ hn').mpr hlo
    linarith only [bound]
  have aLimit (x : Fin d → ℝ) (hx : x ∈ interior F) :
      Tendsto (fun n => a n (fixedCellFloorMode n x)) atTop (𝓝 (roof x)) :=
    rDir x hx _ (fixedCell_floor_eventually_mem_grade hx) (fixedCell_floor_slope_tendsto x)
  obtain ⟨integrable, converge⟩ := fixedCell_lattice_dct F hF cF K hK a roof hC aBound aLimit
  have extension : (interior F).indicator roof = roof := by
    funext x
    by_cases hx : x ∈ interior F
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, ro x hx]
  rw [extension] at integrable converge
  refine ⟨K, roof, hK, integrable, rb, ro, rDir, converge.congr ?_⟩
  intro n
  simp only [a, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div, div_div, pow_succ']

end C181Broader
