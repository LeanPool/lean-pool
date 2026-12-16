/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegPredictable.Defs
public import LeanPool.FPPFluctuations.Lattice.RegGain.Width
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.RegGain.Segment
import LeanPool.FPPFluctuations.Lattice.StrictCmp
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! The all-geodesic heavy-edge estimate for the fresh variance box. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- The box failure is covered by the direction failure and the long-heavy-path failure. -/
theorem reg_measure_heavy_box_failure_le_of_inputs
    (h_reg_measure_geodesic_direction_failure_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ K : ℝ, 0 < K ∧ ∃ D : ℕ, 1 ≤ D ∧
          ∀ ε : ℝ, 0 < ε → ∀ p : ℝ, 0 < p → ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, 6 ≤ N ∧
            ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
            P {ω | ∃ w : (latticeGraph 1).Walk 0 (regTarget n t),
              w.IsPath ∧ walkCost ω w = passageTime ω 0 (regTarget n t) ∧
              ((∃ x ∈ w.support, K * n < ‖point x‖) ∨
                ∃ j k : ℕ, j ≤ k ∧ k ≤ w.length ∧
                  let z := point (w.getVert k) - point (w.getVert j)
                  Real.log n ^ D ≤ ‖z‖ ∧
                  ε < ‖‖z‖⁻¹ • z - ‖pt2 1 t‖⁻¹ • pt2 1 t‖)} ≤
              ENNReal.ofReal (A * (n : ℝ) ^ (-p)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (v : ℝ≥0) (D : ℕ) (c : ℝ), minWeight F < v ∧ 1 ≤ D ∧ 0 < c ∧
      ∀ p : ℝ, 0 < p → ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, 6 ≤ N ∧
        ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
          let b := regVarianceWidth D n
          P {ω | ∃ (w : (latticeGraph 1).Walk 0 (regTarget n t)),
            w.IsPath ∧ walkCost ω w = passageTime ω 0 (regTarget n t) ∧
            ∃ i ∈ regMiddle n, ∃ y : ℤ, regFirstHit i w = some (vtx i y) ∧
              (regHeavyIn v i y b ω w : ℝ) < c * b} ≤ ENNReal.ofReal (A * (n : ℝ) ^ (-p)) := by
  obtain ⟨K, hK, D, hD, hdir⟩ :=
    h_reg_measure_geodesic_direction_failure_le F hexp hatom P hP μ hμ
  obtain ⟨v, hv, _, θ, c, C, hθ, hc, hC, hcmp⟩ :=
    exists_strictComparison_of_atom_lt_half F hexp hatom
  let M := ⌈K⌉₊
  let B := (2 * (M : ℝ) + 1) ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨v, D, θ / 3, hv, hD, by positivity, fun p hp => ?_⟩
  obtain ⟨A, hA, N, hN, hfailure⟩ := hdir (1 / 4) (by norm_num) p hp
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (regGain_eventually_width_bounds hD hc p)
  refine ⟨A + C * B, by positivity, max N N', hN.trans (le_max_left _ _), ?_⟩
  intro t ht n hn
  let b := regVarianceWidth D n
  let V := stripCompareBox 0 (M * n)
  obtain ⟨hb, hbn, hcut, htail⟩ := hN' n ((le_max_right _ _).trans hn)
  have hn₁ : 1 ≤ n := by omega
  have hcard : (V.card : ℝ) ≤ B * (n : ℝ) ^ 2 := by
    have hc' : (V.card : ℝ) ≤ (2 * (M : ℝ) * n + 1) ^ 2 := by
      exact_mod_cast (show V.card ≤ (2 * M * n + 1) ^ 2 by
        simpa only [V, mul_assoc] using stripCompare_card_box_le 0 (M * n))
    have hh : 2 * (M : ℝ) * n + 1 ≤ (2 * (M : ℝ) + 1) * n := by
      rw [add_mul, one_mul]
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
      exact add_le_add_right hnR _
    exact hc'.trans (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hh _)
  let E : Set (Config 1) :=
    {ω | ∃ w : (latticeGraph 1).Walk 0 (regTarget n t),
      w.IsPath ∧ walkCost ω w = passageTime ω 0 (regTarget n t) ∧
      ((∃ x ∈ w.support, K * n < ‖point x‖) ∨
        ∃ j k : ℕ, j ≤ k ∧ k ≤ w.length ∧
          let z := point (w.getVert k) - point (w.getVert j)
          Real.log n ^ D ≤ ‖z‖ ∧
          1 / 4 < ‖‖z‖⁻¹ • z - ‖pt2 1 t‖⁻¹ • pt2 1 t‖)}
  let H : Set (Config 1) := {ω | ∃ x ∈ V,
      ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧
        b / 3 ≤ γ.length ∧ (heavyCount v ω γ : ℝ) < θ * γ.length}
  have hE : P E ≤ ENNReal.ofReal (A * (n : ℝ) ^ (-p)) :=
    hfailure t ht n ((le_max_left _ _).trans hn)
  have hH : P H ≤ ENNReal.ofReal (C * B * (n : ℝ) ^ (-p)) := by
    refine ((hcmp P hP).1 V (b / 3) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C * (B * (n : ℝ) ^ 2) * Real.exp (-(c * (b / 3 : ℕ))) := by gcongr
      _ = C * B * ((n : ℝ) ^ 2 * Real.exp (-(c * (b / 3 : ℕ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  have hevents : P (E ∪ H) ≤ ENNReal.ofReal ((A + C * B) * (n : ℝ) ^ (-p)) := by
    refine (measure_union_le E H).trans ((add_le_add hE hH).trans_eq ?_)
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono ?_).trans hevents
  rintro ω ⟨w, hw, hwcost, i, hi, y, hy, hfew⟩
  by_cases hω : ω ∈ E
  · exact Or.inl hω
  right
  have hradius (x : Vertex 1) (hx : x ∈ w.support) : x ∈ V := by
    have hR : ‖point x‖ ≤ K * n := le_of_not_gt fun h => hω ⟨w, hw, hwcost, Or.inl ⟨x, hx, h⟩⟩
    apply stripCompare_mem_box
    rw [point_zero, sub_zero, Nat.cast_mul]
    exact hR.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  have hd (a k : ℕ) (hak : a ≤ k) (hkw : k ≤ w.length) :
      let z := point (w.getVert k) - point (w.getVert a)
      Real.log n ^ D ≤ ‖z‖ → ‖‖z‖⁻¹ • z - ‖pt2 1 t‖⁻¹ • pt2 1 t‖ ≤ 1 / 4 := by
    intro z hz
    exact le_of_not_gt fun he => hω ⟨w, hw, hwcost, Or.inr ⟨a, k, hak, hkw, hz, he⟩⟩
  obtain ⟨x, hx, z, q, hq, hql, hcompare⟩ :=
    regGain_heavy_segment ht hb hbn hcut hi w hw hy hd v ω
  have hlong : (b / 3 : ℕ) ≤ q.length := by
    have hh : ((b / 3 : ℕ) : ℝ) ≤ (b : ℝ) / 3 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
      exact_mod_cast (show b / 3 * 3 ≤ b by omega)
    exact_mod_cast hh.trans hql
  refine ⟨x, hradius x hx, z, q, hq, hlong, ?_⟩
  exact ((Nat.cast_le.mpr hcompare).trans_lt hfew).trans_le (calc
    θ / 3 * (b : ℝ) = θ * ((b : ℝ) / 3) := by ring
    _ ≤ θ * q.length := mul_le_mul_of_nonneg_left hql hθ.le)

end FPPLattice
