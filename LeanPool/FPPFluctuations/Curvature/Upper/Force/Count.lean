/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Defs
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
public import LeanPool.FPPFluctuations.Lattice.ScForceCov
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Upper.Force.Geometry
import LeanPool.FPPFluctuations.Curvature.Upper.Force.Comparison
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Half.Comparison
import LeanPool.FPPFluctuations.Lattice.ScForce.TubeGeometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A chart crossing supplies a linear count of heavy edges in the tube (pl:1240–1243). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem force_round_mono : Monotone (round : ℝ → ℤ) := by
  intro a b hab
  simp only [round_eq]
  exact Int.floor_mono (add_le_add hab le_rfl)

private theorem force_chart_of_sign (n : ℕ) {t : ℝ} {σ : ℤ}
    (hσ : (σ : ℝ) = SignType.sign t) :
    |σ| ≤ 1 ∧ 0 ≤ (σ : ℝ) * t ∧ 0 ≤ σ * round ((n : ℝ) * t) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hs : (σ : ℝ) = -1 := by simpa only [sign_neg ht, SignType.coe_neg_one] using hσ
    have hs' : σ = -1 := by exact_mod_cast hs
    have hy : round ((n : ℝ) * t) ≤ 0 := by
      simpa only [round_zero] using force_round_mono (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg n) ht.le)
    exact ⟨by simp [hs'], by simpa only [hs, neg_one_mul] using neg_nonneg.mpr ht.le,
      by simpa only [hs', neg_one_mul] using neg_nonneg.mpr hy⟩
  · have hs : (σ : ℝ) = 0 := by simpa using hσ
    have hs' : σ = 0 := by exact_mod_cast hs
    simp [hs']
  · have hs : (σ : ℝ) = 1 := by simpa only [sign_pos ht, SignType.coe_one] using hσ
    have hs' : σ = 1 := by exact_mod_cast hs
    have hy : 0 ≤ round ((n : ℝ) * t) := by
      simpa only [round_zero] using force_round_mono (mul_nonneg (Nat.cast_nonneg n) ht.le)
    exact ⟨by simp [hs'], by simpa only [hs, one_mul] using ht.le,
      by simpa only [hs', one_mul] using hy⟩

private theorem force_choose_chart (μ : PtNorm 1) (ρ : ℝ) (n : ℕ) (t : ℝ) :
    ∃ σ : ℤ, ((σ = 0 ∧ |upperSecant μ ρ 1 n t| ≤ 7 / 8 * μ.val (pt2 0 1)) ∨
        (7 / 8 * μ.val (pt2 0 1) < |upperSecant μ ρ 1 n t| ∧ (σ : ℝ) = SignType.sign t)) ∧
      |σ| ≤ 1 ∧ 0 ≤ (σ : ℝ) * t ∧ 0 ≤ σ * round ((n : ℝ) * t) := by
  by_cases h : |upperSecant μ ρ 1 n t| ≤ 7 / 8 * μ.val (pt2 0 1)
  · exact ⟨0, Or.inl ⟨rfl, h⟩, by norm_num⟩
  have hex : ∃ σ : ℤ, (σ : ℝ) = SignType.sign t := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact ⟨-1, by simp only [sign_neg ht, SignType.coe_neg_one, Int.cast_neg, Int.cast_one]⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp only [sign_pos ht, SignType.coe_one, Int.cast_one]⟩
  obtain ⟨σ, hσ⟩ := hex
  exact ⟨σ, Or.inr ⟨lt_of_not_ge h, hσ⟩, force_chart_of_sign n hσ⟩

/-- On the localized event a minimizing crossing has a linear number of heavy edges. -/
theorem force_exists_heavy_tube_edges (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ μp : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (v : ℝ≥0) (hμp : IsTimeConstant (P.map (bumpConfig v)) μp) (c : ℝ) (hc : 0 < c)
    (hgap : ∀ x y : Vertex 1,
      μ.val (point y - point x) + c * ‖point y - point x‖ ≤ μp.val (point y - point x))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (n₀ : ℕ)
    (htube : ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      ∀ σ : ℤ, ((σ = 0 ∧ |upperSecant μ ρ 1 n t| ≤ 7 / 8 * μ.val (pt2 0 1)) ∨
          (7 / 8 * μ.val (pt2 0 1) < |upperSecant μ ρ 1 n t| ∧ (σ : ℝ) = SignType.sign t)) →
      (3 / 4 : ℝ≥0∞) ≤ P {ω | ∀ (γ : (latticeGraph 1).Walk 0 (vtx n (round ((n : ℝ) * t)))),
        γ.IsPath → (walkCost ω γ : ℝ≥0∞) = (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ≥0∞) →
        ∀ q ∈ γ.support, 0 ≤ corColumn σ q →
          corColumn σ q ≤ n + σ * round ((n : ℝ) * t) →
          |(q.2 0 : ℝ) - t * corColumn σ q / (1 + σ * t)| ≤ C₀ * upperWidth μ ρ 1 n t}) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      ∃ E : Finset (Edge 1), (E.card : ℝ) ≤ 24 * C₀ * n * upperWidth μ ρ 1 n t ∧
        ENNReal.ofReal (1 / 2) ≤ P {ω | c / 4 * (n : ℝ) ≤
          ∑ e ∈ E, (scHeavyGeodesicEdge v (vtx n (round ((n : ℝ) * t))) e).indicator
            (fun _ => (1 : ℝ)) ω} := by
  classical
  obtain ⟨a, A, ha, _, hwidth⟩ := scWidth_envelopeB_bounds μ hρ hρ' 1
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ρ) atTop atTop :=
    (tendsto_rpow_atTop hρ).comp tendsto_natCast_atTop_atTop
  obtain ⟨Nr, hNr⟩ := eventually_atTop.1
    ((hpow.const_mul_atTop (mul_pos hC₀ (mul_pos ha ha))).eventually_ge_atTop (1 : ℝ))
  let D := max 1 (max (6 * C₀ * A ^ 2) (6 + 4 * (C₀ * A ^ 2)))
  obtain ⟨Ng, hNg⟩ := force_measure_small_bump_gap F hF P hP v μ μp hμ hμp c hc hgap D
    (le_max_left _ _)
  refine ⟨max 1 (max n₀ (max Nr Ng)), by omega, ?_⟩
  intro n hn t ht
  have hn₁ : 1 ≤ n := by omega
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  let w := upperWidth μ ρ 1 n t
  let z := vtx n (round ((n : ℝ) * t))
  obtain ⟨_, hwlow, hwR, hRQ, hQlow, hQup⟩ := hwidth t ht n hn₁
  have hQ₀ : 0 ≤ envelopeB μ ρ 1 n t :=
    (mul_nonneg ha.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hQlow
  have hr : 1 ≤ C₀ * w := calc
    _ ≤ (C₀ * (a * a)) * (n : ℝ) ^ ρ := hNr n (by omega)
    _ = C₀ * (a * (a * (n : ℝ) ^ ρ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hQlow ha.le).trans hwlow) hC₀.le
  have hw : w ≤ A ^ 2 * n := calc
    _ ≤ envelopeB μ ρ 1 n t ^ 2 := hwR.trans hRQ
    _ ≤ (A * Real.sqrt n) ^ 2 := pow_le_pow_left₀ hQ₀ hQup 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  obtain ⟨σ, hσt, hσ, hsign, hround⟩ := force_choose_chart μ ρ n t
  let s := t / (1 + (σ : ℝ) * t)
  have hlam : 1 ≤ 1 + (σ : ℝ) * t := by linarith only [hsign]
  have hs : |s| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (zero_le_one.trans hlam)]
    exact (div_le_one (zero_lt_one.trans_le hlam)).mpr (ht.trans hlam)
  obtain ⟨V, hV, hcard⟩ := force_exists_chart_tube_vertices σ n s (C₀ * w)
    (zero_le_one.trans hr)
  obtain ⟨E, hEcard, hE⟩ := scForce_exists_internal_edges V
  have hVcard : (V.card : ℝ) ≤ 6 * C₀ * n * w := calc
    _ ≤ (n + 1) * (2 * (C₀ * w) + 1) := hcard
    _ ≤ (2 * n) * (3 * (C₀ * w)) :=
      mul_le_mul (by linarith only [hnR]) (by linarith only [hr]) (by positivity) (by positivity)
    _ = _ := by ring
  refine ⟨E, ?_, ?_⟩
  · have hEcard' : (E.card : ℝ) ≤ (V.card : ℝ) * 4 := by exact_mod_cast hEcard
    linarith only [hEcard', hVcard]
  let B : Set (Config 1) := {ω | ∃ x ∈ V, ∃ y ∈ V, (n : ℝ) / 2 ≤ ‖point y - point x‖ ∧
    (passageTime (bumpConfig v ω) x y : ℝ) - passageTime ω x y < c / 4 * n}
  have hB : P B ≤ ENNReal.ofReal (1 / 4) := by
    apply hNg n hn₁ (by omega) V
    · calc
        _ ≤ 6 * C₀ * n * w := hVcard
        _ ≤ 6 * C₀ * n * (A ^ 2 * n) := mul_le_mul_of_nonneg_left hw (by positivity)
        _ = (6 * C₀ * A ^ 2) * (n : ℝ) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right 1 _)) (sq_nonneg _)
    · intro x hx y hy
      calc
        _ ≤ 6 * n + 4 * (C₀ * w) :=
          force_chart_dist_upper hσ hs ((hV x).mp hx) ((hV y).mp hy)
        _ ≤ (6 + 4 * (C₀ * A ^ 2)) * (n : ℝ) := by
          linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 4 * C₀ by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right 1 _)) (Nat.cast_nonneg _)
  let L : Set (Config 1) := {ω | ∀ (γ : (latticeGraph 1).Walk 0 z),
    γ.IsPath → (walkCost ω γ : ℝ≥0∞) = (passageTime ω 0 z : ℝ≥0∞) →
    ∀ q ∈ γ.support, 0 ≤ corColumn σ q →
      corColumn σ q ≤ n + σ * round ((n : ℝ) * t) →
      |(q.2 0 : ℝ) - t * corColumn σ q / (1 + σ * t)| ≤ C₀ * w}
  have hL : ENNReal.ofReal (3 / 4) ≤ P L := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [show ENNReal.ofReal (3 : ℝ) = 3 by norm_num,
      show ENNReal.ofReal (4 : ℝ) = 4 by norm_num]
    exact htube n (by omega) t ht σ hσt
  have hdiff : ENNReal.ofReal (1 / 2) ≤ P (L \ B) := by
    rw [show (1 / 2 : ℝ) = 3 / 4 - 1 / 4 by norm_num, ENNReal.ofReal_sub _ (by norm_num)]
    exact (tsub_le_tsub hL hB).trans le_measure_sdiff
  refine hdiff.trans (measure_mono_ae ?_)
  filter_upwards [CurvatureVariance.Infra.Geodesics.ae_exists_isPath_walkCost_eq_passageTime
    le_rfl F hF.assumptionW.2 P hP] with ω hgeo hω
  obtain ⟨γ, hp, hcγ⟩ := hgeo 0 z
  have hz : corColumn σ z = n + σ * round ((n : ℝ) * t) := rfl
  obtain ⟨x, y, q, hq, hx, hy, hbox⟩ :=
    force_exists_chart_subwalk hσ γ (show corColumn σ 0 ≤ 0 by simp [corColumn])
      (show (0 : ℤ) < (n : ℤ) by exact_mod_cast (show 0 < n by omega))
      (show (n : ℤ) ≤ corColumn σ z by rw [hz]; omega)
  have hqV (p : Vertex 1) (hpq : p ∈ q.support) : p ∈ V := by
    obtain ⟨hlo, hhi⟩ := hbox p hpq
    have hpL := hω.1 γ hp (congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hcγ) p
      (hq.support_subset hpq) hlo (hhi.trans (by omega))
    exact (hV p).2 ⟨hlo, hhi, by simpa only [s, div_mul_eq_mul_div, mul_comm t] using hpL⟩
  have hsep : (n : ℝ) / 2 ≤ ‖point y - point x‖ := by
    have hl := force_chart_dist_lower hσ x y
    rw [corColumn_sub, hx, hy, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hl
    rw [Int.cast_natCast] at hl
    linarith only [hl]
  have hgap' : c / 4 * (n : ℝ) ≤
      (passageTime (bumpConfig v ω) x y : ℝ) - passageTime ω x y :=
    le_of_not_gt fun h => hω.2 ⟨x, hqV x q.start_mem_support, y, hqV y q.end_mem_support, hsep, h⟩
  have hqcost := force_walkCost_eq_passageTime_of_subwalk hq hcγ
  rw [← hqcost] at hgap'
  exact hgap'.trans ((passageTime_bumpConfig_sub_walkCost_le_heavyCount v ω q).trans
    (force_heavyCount_le_sum γ q hq hp hcγ v E fun e he => hE e fun p hp' => hqV p (he p hp')))

end FPPCurvature
