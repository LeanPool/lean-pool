/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Defs
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Upper.Force.Count
import LeanPool.FPPFluctuations.Curvature.Upper.Force.Geometry
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Lattice.Classical.BumpPassage
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy
import LeanPool.FPPFluctuations.Lattice.ScForce.Covariance
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! The covariance lower bound forces the scale product bound (pl:1219–1221, pl:1240–1255). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem force_rounded_variance (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (b : ℝ) (hb : 0 < b)
    (hB : ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 → b ≤ envelopeB μ ρ 1 n t)
    (C : ℝ) (hC : 0 < C)
    (hvar : ∀ (n : ℕ), 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
      MemLp (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) 2 P ∧
        evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
          ENNReal.ofReal ((C * envelopeB μ ρ 1 n ((y : ℝ) / n)) ^ 2)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      let T := fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)
      MemLp T 2 P ∧ variance T P ≤ (D * envelopeB μ ρ 1 n t) ^ 2 := by
  obtain ⟨K, hK, hshift⟩ := envelopeB_shift μ hρ hρ'.le
  refine ⟨C * (K * (1 + b⁻¹)), by positivity, ?_⟩
  intro n hn t ht
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hnR
  let y := round ((n : ℝ) * t)
  let s := (y : ℝ) / n
  let Q := envelopeB μ ρ 1 n t
  have hround : |(y : ℝ) - n * t| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round _
  have hy : |(y : ℝ)| ≤ 2 * n := by
    have htri := abs_sub_le (y : ℝ) ((n : ℝ) * t) 0
    rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg hn₀.le] at htri
    linarith only [htri, hround, hnR, mul_le_mul_of_nonneg_left ht hn₀.le]
  have hsqrt : Real.sqrt ((n : ℝ) * |s - t|) ≤ 1 := by
    rw [← Real.sqrt_one, ← abs_of_nonneg hn₀.le, ← abs_mul]
    apply Real.sqrt_le_sqrt
    change |(n : ℝ) * ((y : ℝ) / n - t)| ≤ 1
    rw [mul_sub, mul_div_cancel₀ _ hn₀.ne']
    exact hround.trans (by norm_num)
  have hQ := hB n hn t ht
  have hbQ : 1 ≤ b⁻¹ * Q := by
    rw [inv_mul_eq_div, le_div_iff₀ hb, one_mul]
    exact hQ
  have hsQ : envelopeB μ ρ 1 n s ≤ (K * (1 + b⁻¹)) * Q := calc
    _ ≤ K * (Q + 1 * Real.sqrt ((n : ℝ) * |s - t|)) := hshift t s 1 n zero_lt_one hnR
    _ ≤ K * (Q + b⁻¹ * Q) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hsqrt.trans hbQ)) hK.le
    _ = _ := by ring
  obtain ⟨hT, hTV⟩ := hvar n hn y hy
  refine ⟨hT, ?_⟩
  rw [← ofReal_variance hT] at hTV
  have hvar' := ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hTV
  rw [ENNReal.toReal_ofReal (variance_nonneg _ _)] at hvar'
  have hs₀ : 0 ≤ envelopeB μ ρ 1 n s :=
    (scaleRA_spec μ zero_lt_one hn₀ s).1.le.trans (scaleRA_le_envelopeB μ hρ zero_lt_one hnR s)
  refine hvar'.trans (pow_le_pow_left₀ (mul_nonneg hC.le hs₀) ?_ 2)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsQ hC.le

private theorem force_product_of_count {n a C D w Q R : ℝ} (hn : 0 < n)
    (ha : 0 < a) (hC : 0 < C) (hw : w ≤ R * Q)
    (h : (a * n) ^ 2 ≤ C * n * w * (D * Q) ^ 2) :
    n ≤ (C * D ^ 2 / a ^ 2) * R * Q ^ 3 := by
  have hscaled : n * (a ^ 2 * n) ≤ n * ((C * D ^ 2) * R * Q ^ 3) := calc
    _ = (a * n) ^ 2 := by ring
    _ ≤ C * n * w * (D * Q) ^ 2 := h
    _ ≤ C * n * (R * Q) * (D * Q) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (mul_nonneg hC.le hn.le)) (sq_nonneg _)
    _ = _ := by ring
  have hcancel := (mul_le_mul_iff_right₀ hn).mp hscaled
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
  exact mul_comm n (a ^ 2) ▸ hcancel

/-- Conditional form of (u:forces) (pl:1219–1221). -/
theorem le_mul_scaleR_mul_envelopeB_pow_three_of_inputs
    (h_upper_tube :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1)
        (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 3),
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
          ∀ σ : ℤ, ((σ = 0 ∧ |upperSecant μ ρ 1 n t| ≤ 7 / 8 * μ.val (pt2 0 1)) ∨
              (7 / 8 * μ.val (pt2 0 1) < |upperSecant μ ρ 1 n t| ∧ (σ : ℝ) = SignType.sign t)) →
          (3 / 4 : ℝ≥0∞) ≤ P {ω | ∀ (γ : (latticeGraph 1).Walk 0 (vtx n (round ((n : ℝ) * t)))),
            γ.IsPath → (walkCost ω γ : ℝ≥0∞) =
              (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ≥0∞) →
            ∀ q ∈ γ.support, 0 ≤ corColumn σ q →
              corColumn σ q ≤ n + σ * round ((n : ℝ) * t) →
              |(q.2 0 : ℝ) - t * corColumn σ q / (1 + σ * t)| ≤ C₀ * upperWidth μ ρ 1 n t})
    (h_passageTime_moments_le_envelopeB :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ)
        (_hρ' : ρ < 1 / 2) (K : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ K * n →
          MemLp (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) 2 P ∧
          (∫ ω, |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)| ∂P) ≤
              C * envelopeB μ ρ 1 n ((y : ℝ) / n) ∧
          evariance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P ≤
              ENNReal.ofReal ((C * envelopeB μ ρ 1 n ((y : ℝ) / n)) ^ 2))
    (h_exists_strictComparison_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F),
        ∃ v : ℝ≥0, minWeight F < v ∧ 0 < F (Ici v) ∧ ∃ c : ℝ, 0 < c ∧
          ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
            ∀ μ μp : PtNorm 1, IsTimeConstant P μ → IsTimeConstant (P.map (bumpConfig v)) μp →
              ∀ a b : ℝ, μ.val (pt2 a b) + c * ‖pt2 a b‖ ≤ μp.val (pt2 a b) ∧
                (minWeight F : ℝ) * (|a| + |b|) + c * ‖pt2 a b‖ ≤ μ.val (pt2 a b))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      (n : ℝ) ≤ C * scaleR μ n t * envelopeB μ ρ 1 n t ^ 3 := by
  have hρ₂ : ρ < 1 / 2 := hρ'.trans (by norm_num)
  obtain ⟨v, hv, _, c, hc, hcmp⟩ := h_exists_strictComparison_of_useful F hF
  obtain ⟨μp, hμp⟩ := exists_isTimeConstant_map_bumpConfig F hF.assumptionW P hP v
  have hgap (x y : Vertex 1) :
      μ.val (point y - point x) + c * ‖point y - point x‖ ≤ μp.val (point y - point x) := by
    rw [← point_sub, force_point_eq_pt2]
    exact (hcmp P hP μ μp hμ hμp _ _).1
  obtain ⟨C₀, hC₀, n₀, hloc⟩ := h_upper_tube F hF P hP μ hμ ρ hρ hρ'
  obtain ⟨N, hN, hcount⟩ := force_exists_heavy_tube_edges F hF P hP μ μp hμ ρ hρ hρ₂
    v hμp c hc hgap C₀ hC₀ n₀ hloc
  obtain ⟨b, _, hb, _, hrough⟩ := scaleRA_rough_of_abs_le μ 1
  have hRlow (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : |t| ≤ 1) : b ≤ scaleR μ n t := by
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    simpa only [one_pow, mul_one, scaleRA_one] using (hrough t ht 1 n le_rfl hn₀).1
  have hQlow (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : |t| ≤ 1) : b ≤ envelopeB μ ρ 1 n t := by
    have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    refine (hRlow n hn t ht).trans ?_
    simpa only [scaleRA_one] using scaleRA_le_envelopeB μ hρ zero_lt_one hnR t
  obtain ⟨C, hC, hmoment⟩ := h_passageTime_moments_le_envelopeB F hF P hP μ hμ ρ hρ hρ₂ 2
  obtain ⟨D, _, hvar⟩ := force_rounded_variance P μ hρ hρ₂ b hb hQlow C hC
    (fun n hn y hy => ⟨(hmoment n hn y hy).1, (hmoment n hn y hy).2.2⟩)
  let mid : ℝ≥0 := (v + minWeight F) / 2
  let k := ((v : ℝ) - (minWeight F : ℝ)) / 2 * (F (Iic mid)).toReal
  have hvR : (minWeight F : ℝ) < (v : ℝ) := NNReal.coe_lt_coe.mpr hv
  have hmid : minWeight F < mid := by
    apply NNReal.coe_lt_coe.mp
    change (minWeight F : ℝ) < ((v + minWeight F) / 2 : ℝ≥0)
    push_cast
    linarith only [hvR]
  have hk : 0 < k := mul_pos (div_pos (sub_pos.mpr hvR) (by norm_num))
    (reg_measure_Iic_pos_of_minWeight_lt F hmid)
  let a := k * c / 8
  have ha : 0 < a := by dsimp [a]; positivity
  let large := 24 * C₀ * D ^ 2 / a ^ 2
  let small := (N : ℝ) / (b * b ^ 3)
  have hlarge : 0 < large := by dsimp [large]; positivity
  have hsmall : 0 ≤ small := by dsimp [small]; positivity
  refine ⟨max large small, hlarge.trans_le (le_max_left _ _), ?_⟩
  intro n hn t ht
  let Q := envelopeB μ ρ 1 n t
  let R := scaleR μ n t
  have hR := hRlow n hn t ht
  have hQ := hQlow n hn t ht
  have hR₀ := hb.le.trans hR
  have hQ₀ := hb.le.trans hQ
  by_cases hnN : N ≤ n
  · have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let w := upperWidth μ ρ 1 n t
    let z := vtx n (round ((n : ℝ) * t))
    let T (ω : Config 1) : ℝ := passageTime ω 0 z
    obtain ⟨E, hE, hprob⟩ := hcount n hnN t ht
    obtain ⟨hT, hTV⟩ := hvar n hn t ht
    have hlower := scForce_sq_count_le_card_mul_variance F hF.exp_moment hF.assumptionW.2
      P hP v hv z E (c / 4 * (n : ℝ)) (by positivity) hT hprob
    change (k * (c / 4 * (n : ℝ) / 2)) ^ 2 ≤ (E.card : ℝ) * variance T P at hlower
    have h : (a * (n : ℝ)) ^ 2 ≤ 24 * C₀ * n * w * (D * Q) ^ 2 := calc
      _ = (k * (c / 4 * (n : ℝ) / 2)) ^ 2 := by dsimp only [a]; ring
      _ ≤ (E.card : ℝ) * variance T P := hlower
      _ ≤ _ := mul_le_mul hE hTV (variance_nonneg _ _)
        ((Nat.cast_nonneg E.card).trans hE)
    obtain ⟨_, _, _, _, hwidth⟩ := scWidth_envelopeB_bounds μ hρ hρ₂ 1
    have hw : w ≤ R * Q := (hwidth t ht n hn).2.2.1
    exact (force_product_of_count hnR ha (by positivity : 0 < 24 * C₀) hw h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left large small) hR₀)
        (pow_nonneg hQ₀ _))
  · have hnN' : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
    calc
      (n : ℝ) ≤ N := hnN'
      _ = small * (b * b ^ 3) := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ small * (R * Q ^ 3) := mul_le_mul_of_nonneg_left
        (mul_le_mul hR (pow_le_pow_left₀ hb.le hQ 3) (pow_nonneg hb.le _) hR₀) hsmall
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right large small) hR₀) (pow_nonneg hQ₀ _)

end FPPCurvature
