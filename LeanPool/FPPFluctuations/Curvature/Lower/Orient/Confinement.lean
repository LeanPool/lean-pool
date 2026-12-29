/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.Crude.Radius
import LeanPool.FPPFluctuations.Lattice.PowDirect.FreeLocalization

/-! Simultaneous confinement of near-optimal routes from the prescribed starts
(pl:1367–1371). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- All starts in the height range have the same radius bound on one measurable event. -/
theorem orient_exists_confinement_event
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ C₀ : ℝ) (hκ : 0 < κ) (hC₀ : 0 < C₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ q : ℝ, 0 < q →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ G : Set (Config 1), MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) ∧
      ∀ ω ∈ G, ∀ k : ℤ, |(k : ℝ)| ≤ C₀ * n →
      ∀ (f : ℤ → ℝ), (∀ u v : ℤ, |f u - f v| ≤ (μ.val (pt2 0 1) - κ) * |(u : ℝ) - v|) →
      ∀ y : ℤ, ∀ γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y),
        PowNearTerminal n ω f k y γ 3 → ∀ i : ℕ,
          ‖point (γ.getVert i) - point (vtx 0 k)‖ ≤ B * n := by
  obtain ⟨C, c, hC, hc, hradius⟩ :=
    crude_exists_radius F hU.exp_moment hU.assumptionW.2 P hP μ hμ κ hκ
  let B := max 1 (4 * C)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro q _hq
  let D := (2 * C₀ + 3) * C
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (pow_direct_eventually_exp_le_rpow hc (q + 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (he.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop D))
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro n hn
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  obtain ⟨hexp, hD⟩ := hN n ((le_max_right _ _).trans hn)
  let L : ℤ := ⌈C₀ * (n : ℝ)⌉
  let I := Finset.Icc (-L) L
  let Good (k : ℤ) : Set (Config 1) :=
    {ω | ∀ (f : ℤ → ℝ), (∀ u v : ℤ, |f u - f v| ≤ (μ.val (pt2 0 1) - κ) * |(u : ℝ) - v|) →
      ∀ y : ℤ, ∀ γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y),
        PowNearTerminal n ω f k y γ 3 → ∀ i : ℕ,
          ‖point (γ.getVert i) - point (vtx 0 k)‖ ≤ B * n}
  have hprob (k : ℤ) : P (Good k)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(c * n))) := by
    obtain ⟨Y, _, _, htail, _, hae⟩ := hradius (n : ℤ) (by exact_mod_cast hn₂)
      (vtx 0 k) ⟨le_rfl, Int.natCast_nonneg n⟩
    have htail' : P {ω | (n : ℝ) < Y ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * n))) := by
      simpa only [neg_mul] using htail n hn₁
    refine (measure_mono_ae ?_).trans htail'
    filter_upwards [hae] with ω hω hbad
    by_contra! hY
    apply hbad
    intro f hf y γ hnear i
    have hh := ((hω f hf).2.2 3 (by norm_num) y γ hnear.1 hnear.2).2 _
      (Walk.getVert_mem_support γ i)
    have hsum : ((n : ℤ) : ℝ) + 3 + Y ω ≤ 4 * (n : ℝ) := by
      push_cast
      linarith only [hY, show (2 : ℝ) ≤ n by exact_mod_cast hn₂]
    refine hh.trans ((mul_le_mul_of_nonneg_left hsum hC.le).trans ?_)
    rw [show C * (4 * (n : ℝ)) = (4 * C) * n by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hn₀.le
  let E := ⋃ k ∈ I, (Good k)ᶜ
  refine ⟨(toMeasurable P E)ᶜ, (measurableSet_toMeasurable P E).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    refine (measure_biUnion_finset_le I _).trans
      ((Finset.sum_le_sum fun k _ => hprob k).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hcard : (I.card : ℝ) ≤ (2 * C₀ + 3) * n := by
      have hL : 0 ≤ L := Int.ceil_nonneg (by positivity)
      have hi : (I.card : ℝ) = 2 * (L : ℝ) + 1 := by
        dsimp only [I]
        rw [Int.card_Icc]
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      rw [hi]
      linarith only [Int.ceil_lt_add_one (C₀ * (n : ℝ)), hn₁]
    calc
      _ ≤ ((2 * C₀ + 3) * (n : ℝ)) * (C * (n : ℝ) ^ (-(q + 2))) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_left hexp hC.le) (by positivity) (by positivity)
      _ = (D * (n : ℝ)) * (n : ℝ) ^ (-(q + 2)) := by dsimp only [D]; ring
      _ ≤ ((n : ℝ) * n) * (n : ℝ) ^ (-(q + 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hn₀.le) (by positivity)
      _ = _ := by
        rw [← pow_two, ← Real.rpow_natCast, ← Real.rpow_add hn₀]
        congr 1
        push_cast
        ring
  · intro ω hω k hk
    have hkL : |(k : ℝ)| ≤ L := hk.trans (Int.le_ceil _)
    have hkI : k ∈ I := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hkL
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    have hg : ω ∈ Good k := by
      by_contra hbad
      exact hω (subset_toMeasurable P E (mem_iUnion₂.mpr ⟨k, hkI, hbad⟩))
    exact hg

end FPPCurvature
