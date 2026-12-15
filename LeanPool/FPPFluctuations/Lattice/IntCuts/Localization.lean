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
public import LeanPool.FPPFluctuations.Lattice.IntCuts.Scales
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.IntCells.Localization
import Mathlib.Tactic.Linarith

/-! Localization of the interior faces for a walk between rounded central endpoints. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

theorem intCut_mem_floor_cell (x : ℝ) : x ∈ Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) :=
  ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩

theorem intCut_measure_excursion (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b Q W c v D : ℝ) (hQ : 0 < Q) (hc : 0 < c) (hW : 1 ≤ W)
    (m : ℕ) (δ : ℝ≥0∞)
    (hforward : ∀ a i : ℤ,
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ m ∧
        scCoordY t W x ∈ Icc (i : ℝ) (i + 1) ∧
        intFreeCost μ t b Q hQ ω x y < c * |scCoordY t W y - scCoordY t W x| - v} ≤ δ) :
    let y := vtx m (round ((m : ℝ) * t))
    P {ω | ∃ γ : (latticeGraph 1).Walk 0 y, ((walkCost ω γ : ℝ) - scLinear μ t b y) / Q ≤ D ∧
        ∃ z ∈ γ.support, 0 ≤ z.1 ∧ z.1 ≤ (m : ℤ) ∧
          (D + 2 * v) / (2 * c) + 2 < |scCoordY t W z|} ≤ δ + δ := by
  intro y
  let i : ℤ := ⌊scCoordY t W y⌋
  have hY : |scCoordY t W y| ≤ 1 / 2 := by
    change |((round ((m : ℝ) * t) : ℝ) - t * m) / W| ≤ 1 / 2
    rw [abs_div, abs_of_nonneg (zero_le_one.trans hW)]
    apply (div_le_iff₀ (zero_lt_one.trans_le hW)).2
    linarith only [intCut_round_error m t, hW]
  have hi : |(i : ℝ)| ≤ 1 := by
    have hi₀ := Int.floor_le (scCoordY t W y)
    have hi₁ := Int.lt_floor_add_one (scCoordY t W y)
    have hy₀ : (-1 : ℝ) ≤ scCoordY t W y := by linarith only [(abs_le.mp hY).1]
    have hlow : (-1 : ℤ) ≤ i := Int.le_floor.mpr (by exact_mod_cast hy₀)
    exact abs_le.mpr ⟨by exact_mod_cast hlow, by linarith only [hi₀, (abs_le.mp hY).2]⟩
  have h := intCell_measure_walk_excursion_le F P hP μ t b Q W c m v hQ hc δ hforward
    0 m 0 i (by simp) D
  refine (measure_mono ?_).trans h
  rintro ω ⟨γ, hγ, z, hz, hz₀, hzm, hbad⟩
  refine ⟨0, y, rfl, rfl, ?_, intCut_mem_floor_cell _, γ, ?_, z, hz, hz₀, hzm, ?_⟩
  · simp [scCoordY]
  · simpa only [sub_zero] using hγ
  · push_cast
    simp only [abs_zero, zero_add]
    linarith only [hi, hbad]

theorem intCut_measure_half_of_cover (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {G E₁ E₂ E₃ E₄ : Set (Config 1)}
    (h₁ : P E₁ ≤ ENNReal.ofReal (1 / 8)) (h₂ : P E₂ ≤ ENNReal.ofReal (1 / 8))
    (h₃ : P E₃ ≤ ENNReal.ofReal (1 / 8)) (h₄ : P E₄ ≤ ENNReal.ofReal (1 / 8))
    (hcover : ∀ᵐ ω ∂P, ω ∈ G ∪ (E₁ ∪ E₂ ∪ E₃ ∪ E₄)) :
    ENNReal.ofReal (1 / 2) ≤ P G := by
  let E := E₁ ∪ E₂ ∪ E₃ ∪ E₄
  have he : P E ≤ ENNReal.ofReal (1 / 2) := calc
    _ ≤ P E₁ + P E₂ + P E₃ + P E₄ :=
      (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans (by
      repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  have heq : G ∪ E =ᵐ[P] univ := hcover.mono fun _ h => by
    simp only [mem_univ]
    exact iff_true_intro h
  have htotal : 1 ≤ P G + ENNReal.ofReal (1 / 2) := by
    rw [← measure_univ (μ := P), ← measure_congr heq]
    exact (measure_union_le _ _).trans (add_le_add le_rfl he)
  apply (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
  calc
    _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    _ ≤ _ := htotal

end FPPLattice
