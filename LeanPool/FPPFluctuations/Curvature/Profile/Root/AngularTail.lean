/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Angular
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Tails

/-! Probability of a large angular deviation from the reference direction. -/

@[expose] public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

open CurvatureVariance.Infra.FPP

/-- Event that a root minimizer has a vertex at distance at least `r` with excessive angle. -/
def ProfileRootAngleFailure (μ : PtNorm 1) (t : ℝ) (N : ℕ) (e r : ℝ) :
    Set (Config 1) :=
  {ω | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
    IsProfileRootMinimizer μ t N ω π ∧ ∃ z ∈ π.support,
      r ≤ ‖point z‖ ∧ e * ‖point z‖ < |lineOffset t 0 z|}

theorem exists_measure_profileRoot_angle_fail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hC1 : IsC1HolderOnCircle μ (1 / 2))
    {a A C₁ D c₂ C₂ θ₂ G β e k : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hC₁ : 0 < C₁)
    (hD : 0 < D) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂) (hθ₂ : 0 < θ₂)
    (hG : 0 < G) (hβ : 0 ≤ β) (hβ' : β < 1) (he : 0 < e) (hk : 0 < k)
    (hg : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N →
      scaleR μ N t ≤ G * (N : ℝ) ^ β ∧ scaleW μ N t ≤ G * (N : ℝ) ^ β)
    (hcells : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℝ, 1 ≤ N → ∀ b : ℝ, 1 ≤ b →
      P {ω | ¬ ProfileRootCellsGood μ t N a A b ω} ≤ ENNReal.ofReal (C₁ * Real.exp (-(a * b))))
    (hcost : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N → ∀ b : ℝ, 1 ≤ b →
      P {ω | ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω ∧
        ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
          IsProfileRootMinimizer μ t N ω π ∧
          D * b * scaleR μ N t < reducedCost μ t (deriv (slopeCost μ) t) ω π} ≤
        ENNReal.ofReal (C₂ * Real.exp (-(c₂ * b ^ θ₂)))) :
    ∃ B₀ c C θ : ℝ, 1 ≤ B₀ ∧ 0 < c ∧ 0 < C ∧ 0 < θ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 2 ≤ N → ∀ b : ℝ, B₀ ≤ b →
        P (ProfileRootAngleFailure μ t N e (k * b)) ≤ ENNReal.ofReal (C * Real.exp (-(c * b ^ θ)))
          := by
  obtain ⟨m₀, K, c₃, C₃, hm₀, hK, hc₃, hC₃, hrad⟩ :=
    exists_measure_profileRoot_radial_fail F hU P hP μ hμ
  obtain ⟨η, M, hη, hM, hang⟩ :=
    exists_profileRoot_angle_control μ hS hC1 ha hA hD hG hβ hβ' hK he hg
  let B₀ := max 1 (2 * max M (m₀ : ℝ) / k)
  let c := min (a * (k / 2) ^ η) (min (c₂ * (k / 2) ^ (η * θ₂)) (c₃ * (k / 2) ^ (3 / 5 : ℝ)))
  let θ := min η (min (η * θ₂) (3 / 5 : ℝ))
  have hc : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hθ : 0 < θ := lt_min hη (lt_min (mul_pos hη hθ₂) (by norm_num))
  refine ⟨B₀, c, C₁ + C₂ + C₃, θ, le_max_left _ _, hc, by positivity, hθ,
    fun t ht N hN b hb => ?_⟩
  let m := ⌈k * b / 2⌉₊
  let v := (m : ℝ) ^ η
  have hb₁ := (le_max_left 1 _).trans hb
  have hmr := Nat.le_ceil (k * b / 2)
  have hkB : max M (m₀ : ℝ) ≤ k * b / 2 := by
    have hh := (div_le_iff₀ hk).mp ((le_max_right 1 _).trans hb)
    linarith only [hh]
  have hmM := (le_max_left M (m₀ : ℝ)).trans (hkB.trans hmr)
  have hmm₀ : m₀ ≤ m := by exact_mod_cast ((le_max_right M (m₀ : ℝ)).trans (hkB.trans hmr))
  have hm₁ : (1 : ℝ) ≤ m := hM.trans hmM
  have hmp : (m : ℝ) ≤ k * b := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ k * b / 2 by positivity)
    have h := hM.trans ((le_max_left M (m₀ : ℝ)).trans hkB)
    exact hh.le.trans (by linarith only [h])
  have hv : 1 ≤ v := Real.one_le_rpow hm₁ hη.le
  let E₁ := {ω | ¬ ProfileRootCellsGood μ t N a A v ω}
  let E₂ := {ω | ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 N 0 ω ∧
    ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)),
      IsProfileRootMinimizer μ t N ω π ∧
      D * v * scaleR μ N t < reducedCost μ t (deriv (slopeCost μ) t) ω π}
  let E₃ := {ω | ¬ ProfileRootRadialGood μ N m K (vtx 0 0) ω}
  have hsub : ProfileRootAngleFailure μ t N e (k * b) ⊆ (E₁ ∪ E₂) ∪ E₃ := by
    rintro ω ⟨j, π, hmin, z, hz, hnorm, hoff⟩
    by_contra hout
    have hcell := not_not.mp fun h => hout (Or.inl (Or.inl h))
    have htest := not_not.mp fun h => hout (Or.inr h)
    have hbot := profileRoot_cells_bot_lt μ t N (by omega) ha.le ω hcell
    have htotal := le_of_not_gt fun h => hout (Or.inl (Or.inr ⟨hbot, j, π, hmin, h⟩))
    exact (not_lt_of_ge (hang m N hmM hN t ht ω hcell htest j π hmin htotal z hz
      (hmp.trans hnorm))) hoff
  have hcmp {p d D' : ℝ} (hp : 0 ≤ p) (hθp : θ ≤ p) (hd : 0 ≤ d) (hD' : 0 ≤ D')
      (hc' : c ≤ d * (k / 2) ^ p) :
      ENNReal.ofReal (D' * Real.exp (-(d * (m : ℝ) ^ p))) ≤
        ENNReal.ofReal (D' * Real.exp (-(c * b ^ θ))) := by
    have hh : (k / 2 * b) ^ p ≤ (m : ℝ) ^ p := by
      exact Real.rpow_le_rpow (by positivity) (by linarith only [hmr]) hp
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hh hd))) hD')).trans ?_
    rw [profileRoot_tail_scale (by positivity) (by positivity)]
    exact profileRoot_tail_weaken hc.le hc' le_rfl hD' hθp hb₁
  have htail₁ : P E₁ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c * b ^ θ))) :=
    (hcells t ht N (by exact_mod_cast (show 1 ≤ N by omega)) v hv).trans
      (hcmp hη.le (min_le_left _ _) ha.le hC₁.le (min_le_left _ _))
  have htail₂ := hcost t ht N (by omega) v hv
  change P E₂ ≤ _ at htail₂
  have htwo : v ^ θ₂ = (m : ℝ) ^ (η * θ₂) :=
    (Real.rpow_mul (by positivity) η θ₂).symm
  rw [htwo] at htail₂
  have htail₂' := htail₂.trans (hcmp (mul_nonneg hη.le hθ₂.le)
    ((min_le_right _ _).trans (min_le_left _ _)) hc₂.le hC₂.le
    ((min_le_right _ _).trans (min_le_left _ _)))
  have htail₃ := (hrad m hmm₀ N hN (vtx 0 0)).trans
    (hcmp (by norm_num) ((min_le_right _ _).trans (min_le_right _ _)) hc₃.le hC₃.le
      ((min_le_right _ _).trans (min_le_right _ _)))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add htail₁ htail₂')) htail₃).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl

end FPPCurvature
