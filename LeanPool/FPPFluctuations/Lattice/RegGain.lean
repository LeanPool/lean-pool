/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegGain.HeavyBox
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.RegGain.Moments
import LeanPool.FPPFluctuations.Lattice.RegGain.ScalePower
import LeanPool.FPPFluctuations.Lattice.RegPredictable
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-!
# The regularity gain

This module assembles the estimates in `regularity.tex:473–526`.
The heavy-box estimate and the predictable covariance use the same threshold.
The width needs to clear the direction cutoff and to grow slowly enough for
the fourth-power bound to improve on the quarter exponent.

At a fixed integer length, the truncated collision hypothesis bounds the
finite sum of squared posteriors per column. On the good event, the term at
the observed first hit supplies the lower bound for each column. The loss is
at most the exceptional probability per column. The rough square-root upper
bound on the intrinsic scale suffices to absorb the tail of order `n⁻²`.

The variance test has mean zero and second moment at most a constant times
the collision sum times the fourth power of the width. The covariance lower
bound is proportional to the width times the collision sum. Applying the
intrinsic variance upper bound and the truncated collision bound then gives
the fourth-power scale inequality. Monotonicity carries the resulting power
to real lengths by taking the integer floor.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regGain_middle_card {n : ℕ} (hn : 6 ≤ n) :
    (n : ℝ) / 6 ≤ ((regMiddle n).card : ℝ) := by
  have hc : n ≤ 6 * (regMiddle n).card := by
    rw [regMiddle, Int.card_Icc]
    omega
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).2
  exact_mod_cast (show n ≤ (regMiddle n).card * 6 by omega)

/-- REG-9, conditional on the upstream direction, collision, and intrinsic variance bounds. -/
theorem exists_reg_scaleR_gt_quarter_of_atom_lt_half_of_inputs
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
    (h_exists_reg_truncated_collision_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ η θ c : ℝ, 0 < η ∧ 0 < θ ∧ 0 < c ∧ ∃ N : ℕ, 6 ≤ N ∧
          ∀ (t : ℝ), |t| ≤ 1 → ∀ (n : ℕ), N ≤ n →
          ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
          (∀ p, MeasurableSet {ω | γ ω = p}) →
          (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
          c * (n : ℝ) ^ θ / scaleR μ n t ^ 2 ≤
            (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
               ∫ ω, (regPosterior P γ i y ω) ^ 2 ∂P) / (regMiddle n).card)
    (h_passageTime_scaleR_bounds_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
              evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
              ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
          (∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * scaleR μ n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x))) ∧
          ENNReal.ofReal c ≤
            P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
                n * slopeCost μ t - c * scaleR μ n t})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ β c : ℝ, (1 / 4 : ℝ) < β ∧ β < 1 / 3 ∧ 0 < c ∧
      ∀ (t : ℝ), |t| ≤ 1 → ∀ (s : ℝ), 1 ≤ s → c * s ^ β ≤ scaleR μ s t := by
  obtain ⟨v, D, c, hv, hD, hc, hheavy⟩ :=
    reg_measure_heavy_box_failure_le_of_inputs h_reg_measure_geodesic_direction_failure_le
      F hexp hatom P hP μ hμ
  obtain ⟨a, ha, hcolumn⟩ :=
    reg_covariance_variance_test_ge_of_minWeight_lt F hexp
      (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ v hv
  obtain ⟨η, θ, d, _, hθ, hd, Ncol, hNcol, hcollision⟩ :=
    h_exists_reg_truncated_collision_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨_, C, _, hC, Nvar, hvariance⟩ :=
    h_passageTime_scaleR_bounds_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨r, K, hr, hK, hscale⟩ := regGain_scale_bounds μ
  obtain ⟨A, hA, Nheavy, _, hbadEvent⟩ := hheavy 2 (by norm_num)
  let τ := min θ (1 / 3)
  have hτ : 0 < τ := lt_min hθ (by norm_num)
  let β := (1 / 4 : ℝ) + τ / 8
  have hβ : (1 / 4 : ℝ) < β := by dsimp [β]; linarith only [hτ]
  have hβ' : β < 1 / 3 := by
    have hh : τ ≤ 1 / 3 := min_le_right _ _
    dsimp [β]
    linarith only [hh]
  let k := (a * c / 2) ^ 2 / 20000
  let c₀ := (k * (d / 6) / C ^ 2) ^ (1 / 4 : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ n : ℕ in atTop,
      (Ncol ≤ n ∧ Nvar ≤ n ∧ Nheavy ≤ n) ∧
      2 * A * K ^ 2 / d ≤ (n : ℝ) ∧
      1 ≤ regVarianceWidth D n ∧
      (regVarianceWidth D n : ℝ) ≤ (n : ℝ) ^ (τ / 4) := by
    filter_upwards [eventually_ge_atTop (max Ncol (max Nvar Nheavy)),
      hcast.eventually_ge_atTop (2 * A * K ^ 2 / d),
      regGain_eventually_width_bounds hD (c := 1) one_pos 2,
      regGain_eventually_width_le_rpow D (δ := τ / 4) (div_pos hτ (by norm_num))]
      with n hN hlarge hwidth₀ hwidth
    exact ⟨⟨by omega, by omega, by omega⟩, hlarge, by have := hwidth₀.1; omega, hwidth⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  have hNat : ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
      c₀ * (n : ℝ) ^ β ≤ scaleR μ n t := by
    intro t ht n hn
    obtain ⟨⟨hncol, hnvar, hnheavy⟩, hlarge, hb, hwidth⟩ := hN n hn
    let b := regVarianceWidth D n
    let Q := scaleR μ n t
    have hn₆ := hNcol.trans hncol
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnpos := zero_lt_one.trans_le hnR
    have hbpos : 0 < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hQr := hscale t ht n hnR
    have hQ : 0 < Q := hr.trans_le hQr.1
    obtain ⟨γ, hγ, hgeo⟩ := exists_reg_measurable_geodesic_of_atom_lt_half F hexp
      (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP
      0 (regTarget n t)
    let S := ∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
      ∫ ω, regPosterior P γ i y ω ^ 2 ∂P
    let card : ℝ := (regMiddle n).card
    have hcard : (n : ℝ) / 6 ≤ card := regGain_middle_card hn₆
    have hcard₀ : 0 < card := (div_pos hnpos (by norm_num)).trans_le hcard
    have hcol : d * (n : ℝ) ^ θ / Q ^ 2 ≤ S / card :=
      hcollision t ht n hncol γ hγ hgeo
    have hcol₀ : 0 < d * (n : ℝ) ^ θ / Q ^ 2 := by positivity
    have hS : 0 < S := (div_pos_iff_of_pos_right hcard₀).1 (hcol₀.trans_le hcol)
    let Bad : Set (Config 1) := {ω | ∃ (w : (latticeGraph 1).Walk 0 (regTarget n t)),
      w.IsPath ∧ walkCost ω w = passageTime ω 0 (regTarget n t) ∧
      ∃ i ∈ regMiddle n, ∃ y : ℤ, regFirstHit i w = some (vtx i y) ∧
        (regHeavyIn v i y b ω w : ℝ) < c * b}
    -- A measurable superset with the same mass lets us restrict the posterior integrals.
    let E := toMeasurable P Bad
    have hE : MeasurableSet E := measurableSet_toMeasurable P Bad
    have hprob : P.real E ≤ A * (n : ℝ) ^ (-(2 : ℝ)) := by
      rw [measureReal_def, measure_toMeasurable]
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbadEvent t ht n hnheavy)
      rwa [ENNReal.toReal_ofReal (by positivity)] at hh
    have hsmall : card * P.real E ≤ S / 2 := by
      have hh := hprob.trans (regGain_exception_le hA hK hd hθ.le hnR hQ hQr.2 hlarge)
      calc
        _ ≤ card * ((d * (n : ℝ) ^ θ / Q ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hh hcard₀.le
        _ ≤ S / 2 := by
          have hcross := (le_div_iff₀ hcard₀).1 hcol
          linarith only [hcross]
    have hgood (i : ℤ) (hi : i ∈ regMiddle n) :
        ∀ᵐ ω ∂P, ω ∉ E → ∀ y ∈ regHeights μ η n t i, regFirstHit i (γ ω) = some (vtx i y) →
          c * (b : ℝ) ≤ (regHeavyIn v i y b ω (γ ω) : ℝ) := by
      filter_upwards [hgeo] with ω hw hω y _hy hy
      exact le_of_not_gt fun hf => hω (subset_toMeasurable P Bad ⟨γ ω, hw.1, hw.2, i, hi, y, hy,
        hf⟩)
    let T (ω : Config 1) : ℝ := passageTime ω 0 (regTarget n t)
    have hV := hvariance t ht n hnvar
    obtain ⟨hT, hupper⟩ := regGain_memLp_variance_le P (T := T) hV.1 (sq_nonneg (C * Q)) hV.2.2.1
    have hlower : k * S / (b : ℝ) ^ 2 ≤ variance T P :=
      regGain_variance_lower F P hP μ η t v n b γ hγ hb hT (hgeo.mono fun _ hw => hw.1)
        E hE ha hc hgood (fun i _ => hcolumn η t n b i γ hγ hgeo) hS hsmall
    have htrunc : (d / 6) * (n : ℝ) ^ (1 + τ) / Q ^ 2 ≤ S := calc
      _ = ((n : ℝ) / 6) * (d * (n : ℝ) ^ τ / Q ^ 2) := by
        rw [Real.rpow_add hnpos, Real.rpow_one]
        ring
      _ ≤ card * (d * (n : ℝ) ^ θ / Q ^ 2) := by
        have hh := Real.rpow_le_rpow_of_exponent_le hnR (min_le_left θ (1 / 3))
        gcongr
      _ ≤ _ := by
        rw [mul_comm]
        exact (le_div_iff₀ hcard₀).1 hcol
    exact regGain_power_from_variance hk hC (div_pos hd (by norm_num)) hnpos hbpos hQ
      hwidth htrunc hlower hupper
  obtain ⟨c', hc', hreal⟩ := regGain_real_lengths μ (by linarith only [hβ] : 0 ≤ β) hc₀ hr
    (fun t ht => (hscale t ht 1 le_rfl).1) N hNat
  exact ⟨β, c', hβ, hβ', hc', hreal⟩

end FPPLattice
