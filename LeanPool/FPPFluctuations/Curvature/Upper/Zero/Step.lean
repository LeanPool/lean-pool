/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Average
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Contact.Basic.Contacts
import LeanPool.FPPFluctuations.Curvature.Contact.Main.Useful
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.CorChart.Geodesic
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.ScBalShift.Penalties
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Application of the useful-law coupling and integrable shift charge to the strip (pl:1142–1161).
-/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory ProbabilityTheory
  Filter Set
open scoped NNReal ENNReal

theorem upper_zero_integrable_test (b : UpperZeroFrame) (hk : |b.chart| ≤ 1) (hN : 2 ≤ b.length)
    (F : Measure ℝ≥0) (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) :
    Integrable (fun ω => (corTime b.chart 0 b.length ω (corVtx b.chart 0 0)
      (corVtx b.chart b.length 0)).toReal) P := by
  let u := corVtx b.chart 0 0
  let v := corVtx b.chart b.length 0
  let r := max 1 (corRadius b.chart (v - u))
  have hN' : (0 : ℤ) + 2 ≤ (b.length : ℤ) := by exact_mod_cast hN
  have hn : (0 : ℤ) ≤ b.length := Int.natCast_nonneg _
  have hu : corInStrip b.chart 0 b.length u := cor_contact_inStrip_left hn 0
  have hv : corInStrip b.chart 0 b.length v := cor_contact_inStrip_right hn 0
  have hu' : u ∈ corBox b.chart u r := by
    change corRadius b.chart (u - u) ≤ r
    simp [corRadius, corColumn, r]
  obtain ⟨γ, _, hj, _⟩ :=
    exists_corWalkIn_box_isPath hk hN' (le_max_left _ _) hu hu'
      (show corRadius b.chart (v - u) ≤ r from le_max_right _ _) hu hv
  refine (IsIIDWeights.integrable_walkCost hP γ hF).mono'
    (measurable_corTimeIn _ _ _).ennreal_toReal.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  change (corTimeIn (corStripEdges b.chart 0 b.length) ω u v).toReal ≤ (walkCost ω γ : ℝ)
  simpa only [ENNReal.coe_toReal] using
    ENNReal.toReal_mono ENNReal.coe_ne_top (corTimeIn_le_walkCost ω (hj.mono Set.inter_subset_left))

theorem upper_zero_ae_chart_geodesic (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (b : UpperZeroFrame) (hk : |b.chart| ≤ 1) (hN : 2 ≤ b.length) :
    ∀ᵐ ω ∂P, ∀ i j : ℤ, ∃ p : (latticeGraph 1).Walk (corVtx b.chart 0 i) (corVtx b.chart b.length
      j),
      p.IsPath ∧ corWalkIn (corStripEdges b.chart 0 b.length) p ∧
        (walkCost ω p : ℝ≥0∞) = corTime b.chart 0 b.length ω (corVtx b.chart 0 i)
          (corVtx b.chart b.length j) := by
  have hN' : (0 : ℤ) + 2 ≤ (b.length : ℤ) := by exact_mod_cast hN
  have hn : (0 : ℤ) ≤ b.length := Int.natCast_nonneg _
  filter_upwards [ae_cor_cost_ball_finite_and_timeIn_attained F hF.assumptionW.2 P hP] with ω hω i j
  exact hω.2 _ _ _ (corTime_lt_top hk hN' ω
    (cor_contact_inStrip_left hn i) (cor_contact_inStrip_right hn j))

theorem upper_zero_average_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : UpperZeroFrame) (_hk : |b.chart| ≤ 1) (_hN : 2 ≤ b.length)
      (_hQ : 0 < b.Q) (_hw : 0 < b.gridWidth) (φ : Fin 2 → ℝ → ℝ) (ξ : ℝ) (_hξ : 0 < ξ)
      (z : EuclideanSpace ℝ (Fin 2)) (Z : Config 1 → ℝ) (_hZ : Integrable Z P)
      (_hlow : ∀ᵐ ω ∂P, ∀ i j, -Z ω - (|b.startHeight i| + |b.endHeight j|) / 4 ≤
        (b.kernel μ ω i j).toReal)
      (L D : ℝ) (_hL : 1 ≤ L) (_hD : 0 ≤ D)
      (_hφ : ∀ i u, |u| / 2 ≤ φ i u)
      (_hder : ∀ i u, HasDerivAt (φ i) (deriv (φ i) u) u)
      (_hDL : ∀ i u v, |deriv (φ i) u - deriv (φ i) v| ≤ D * |u - v|)
      (_hB : ∀ i u, |deriv (φ i) u| ≤ L)
      (_hstrict : StrictConvexOn ℝ univ (φ 0))
      (_hs : ∀ u, |b.vertical μ + b.Q / b.gridWidth * deriv (φ 0) u| ≤ corVertical μ b.chart - κ)
      (_ht : ∀ u, |-b.vertical μ + b.Q / b.gridWidth * deriv (φ 1) u| ≤ corVertical μ b.chart - κ),
      let win := scOfferSelect univ (b.twoOfferReal μ φ ξ z)
      (∀ᵐ ω ∂P, ∀ r : ℝ, let a := win (ω, r)
        b.twoOffer μ φ ξ r ω z a.1 a.2.1 a.2.2 = b.twoMin μ φ ξ r ω z) ∧
      |∫ r in (-(L + 1))..(L + 1), ∫ ω, b.shiftGradient φ ξ z (win (ω, r)) ∂P| ≤
        (4 * D * (L + 1) + C / 2 + 1) * (1 / b.gridWidth + b.gridWidth / (ξ * b.Q ^ 2)) := by
  obtain ⟨C, hC, hcharge⟩ := corShiftCharge_lintegral_le_of_useful F hF P hP μ hμ κ hκ
  obtain ⟨r, hr, hint⟩ := hF.exp_moment
  have hFint := CurvatureVariance.Infra.FPP.integrable_coe_of_exp hr hint
  refine ⟨C, hC, fun b hk hN hQ hw φ ξ hξ z Z hZ hlo L D hL hD hφ hder hDL hB hs h₁ h₂ => ?_⟩
  let cost := b.twoOfferReal μ φ ξ z
  let win := scOfferSelect univ cost
  constructor
  · filter_upwards [hlo] with ω hω s
    have hm := sc_offer_select_spec univ cost (ω, s)
      (b.exists_twoOfferReal_minimizer μ hw φ ξ z (ω, s) (Z ω) hω hφ (mem_univ 0))
    exact (b.twoMin_eq_of_minimizer μ hk hN φ ξ z (ω, s) (win (ω, s))
      (fun a => hm.2 a (mem_univ _))).symm
  have hsLip (s : ℝ) (i j : ℤ) : |b.shiftStart μ (φ 0) s i - b.shiftStart μ (φ 0) s j| ≤
      (corVertical μ b.chart - κ) * |(i : ℝ) - j| := by
    simpa only [UpperZeroFrame.shiftStart, UpperZeroFrame.startHeight, sub_zero] using
      sc_shift_physical_lipschitz (a := 0) (s := s) (hder 0) h₁ (i : ℝ) (j : ℝ)
  have htLip (i j : ℤ) : |b.shiftEnd μ (φ 1) (z 1) i - b.shiftEnd μ (φ 1) (z 1) j| ≤
      (corVertical μ b.chart - κ) * |(i : ℝ) - j| :=
    sc_shift_physical_lipschitz (a := b.offset) (s := z 1) (hder 1) h₂ (i : ℝ) (j : ℝ)
  have hm := upper_zero_strictMono_offer_diff b μ hQ hw hs (hder 0) hξ (z 0)
  have hN' : (2 : ℤ) ≤ b.length := by exact_mod_cast hN
  apply b.avgshift_frame μ hk hN hQ hw φ ξ hξ z P Z hZ hlo
    (upper_zero_integrable_test b hk hN F hFint P hP)
    (upper_zero_ae_chart_geodesic F hF P hP b hk hN) L D C hL hD hC.le hφ hder hDL hB
  · intro n
    refine hcharge b.chart b.length hk hN' _ _ _ _ _
      (.inl ⟨-(n : ℤ), n, by omega, rfl, rfl, hsLip _, hsLip _, ?_⟩) htLip
    rw [Finset.coe_Icc]
    exact hm.strictMonoOn _
  · intro ε hε n
    exact exists_coupling_corBest_le_add_corShiftCharge_of_useful F hF P hP μ hμ κ hκ
      b.chart b.length (-(n : ℤ)) n ε hk hN' (by omega) hε _ _ _
      (hsLip _) (hsLip _) htLip (hm.strictMonoOn _)

end FPPCurvature
