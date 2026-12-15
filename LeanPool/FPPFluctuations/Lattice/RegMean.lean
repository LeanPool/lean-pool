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
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.Lattice.RegStop
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.RegMean.Coupling
import LeanPool.FPPFluctuations.Lattice.RegMean.Lower
import LeanPool.FPPFluctuations.Lattice.RegMean.Tail
import LeanPool.FPPFluctuations.Lattice.RegMean.Trial
import LeanPool.FPPFluctuations.Lattice.RegFlat
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import LeanPool.FPPFluctuations.Lattice.RegGreedy
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.Scale

/-!
# Positive mean cost to a free strip endpoint

This is the positive-mean proposition in regularity.tex, lines 323–340. The conditional
inputs give the nonnegative mean, the full-plane lower tail, the relative
scale powers, intrinsic regularity, and the wide-chart passage-time prior.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- Uniform positive mean and a fourth-moment bound for the real flat-strip minimum. -/
theorem reg_flat_mean_fourth_of_atom_lt_half_of_inputs
    (h_reg_integral_flat_nonneg_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 7 / 4)
        (a a' x : ℤ) (_ha : 2 ≤ |a' - a|),
        0 ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P)
    (h_reg_measure_low_le_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, 1 ≤ s → ∀ h : ℝ,
          let b := deriv (slopeCost μ) t
          let q := scaleR μ s t
          (∀ k : ℕ, 1 ≤ k → k ≤ s →
            P (regLowFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * k))) ∧
            P (regLowTerminalFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * k)))) ∧
          (∀ v : ℝ, 1 ≤ v →
            P (regLowFailure μ t b s h (c₂ / q) (C * v * q)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * v))) ∧
            P (regLowTerminalFailure μ t b s h (c₂ / q) (C * v * q)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * v)))))
    (h_reg_tangent_and_scale_powers_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ p₀ P₀ β₀ β₁ c C u₀ : ℝ,
          1 < p₀ ∧ p₀ ≤ P₀ ∧ 0 < β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
          0 < c ∧ 0 < C ∧ 0 < u₀ ∧
          ∀ t : ℝ, |t| ≤ 1 →
            (∀ u : ℝ, 0 < u → u ≤ u₀ →
              let b := deriv (slopeCost μ) t
              c * secondDiff μ t u ≤ regTangent μ t b u ∧
              regTangent μ t b u ≤ 2 * secondDiff μ t u ∧
              c * secondDiff μ t u ≤ regTangent μ t b (-u) ∧
              regTangent μ t b (-u) ≤ 2 * secondDiff μ t u) ∧
            (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
              c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
              secondDiff μ t v ≤ C * (v / u) ^ P₀ * secondDiff μ t u) ∧
            (∀ r s : ℝ, 1 ≤ r → r ≤ s →
              c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
              scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (h_int_scaleR_growth_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        IsC1HolderOnCircle μ (1 / 2) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_reg_passageTime_scaleR_bounds_wide_chart :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, n₀ ≤ n →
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
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
        let X := fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal
        c * scaleR μ s t ≤ (∫ ω, X ω ∂P) ∧
        (∫ ω, |X ω| ^ 4 ∂P) ≤ C * scaleR μ s t ^ 4 := by
  obtain ⟨hC1, g, hg, hgrowth⟩ := h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ
  obtain ⟨c, J, hc, hJ, N₀, hprior⟩ :=
    h_reg_passageTime_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ
  obtain ⟨Bpos, hBpos, N, hN, htrial⟩ := regMean_origin_trial_bounds F hexp hatom P hP μ hμ
    hC1 g c J hg hc hJ N₀ (fun t ht n hn =>
      (hgrowth t ht 1 n le_rfl (by exact_mod_cast hn)).2.2)
    (fun t ht n hn => (hprior t (ht.trans (by norm_num)) n hn).2.2.2)
  obtain ⟨a₁, a₂, A, ha₁, ha₂, hA, hlow⟩ :=
    h_reg_measure_low_le_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨Bneg, hBneg, hmoment⟩ := regMean_exists_lintegral_pow_le A a₁ hA ha₁ 1 4
  obtain ⟨_, _, _, β, _, R, _, _, _, _, _, hβ, _, hR, _, hpower⟩ :=
    h_reg_tangent_and_scale_powers_of_atom_lt_half F hexp hatom P hP μ hμ
  let B := Bpos + Bneg * A ^ 4
  let V := (c / 2) ^ 3
  have hB : 0 < B := by dsimp [B]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  have hdiff := regDouble_chart_differentiable μ hC1
  let X (t : ℝ) (s : ℕ) (ω : Config 1) := (regFlat μ t (deriv (slopeCost μ) t) 0 s 0 ω).toReal
  have horigin (t : ℝ) (ht : |t| ≤ 1) (s : ℕ) (hs : N ≤ s) :
      MemLp (X t s) 4 P ∧
      (∫ ω, X t s ω ^ 4 ∂P) ≤ B * scaleR μ s t ^ 4 ∧
      V * scaleR μ s t ^ 2 ≤ variance (X t s) P ∧ 0 ≤ ∫ ω, X t s ω ∂P := by
    have hs₂ := hN.trans hs
    have hs₁ : 1 ≤ s := by omega
    have hs₀ : (0 : ℝ) < s := by exact_mod_cast zero_lt_one.trans_le hs₁
    have hwidth : 2 ≤ |(s : ℤ) - 0| := by
      rw [sub_zero, abs_of_nonneg (Int.natCast_nonneg s)]
      exact_mod_cast hs₂
    let q := scaleR μ s t
    let b := deriv (slopeCost μ) t
    have hq : 0 < q := (Provider.scaleR_spec μ hs₀ t).1
    have hmX : Measurable (X t s) := (regFlat_measurable μ t b 0 s 0).ereal_toReal
    obtain ⟨hi, ζ, _, _, hopt⟩ := regFlat_attained_integrable_of_atom_lt_half F hexp hatom P hP
      μ hμ t b (ht.trans (by norm_num)) (reg_deriv_supporting_slope μ (hdiff t)) 0 s 0 hwidth
    have haatt : ∀ᵐ ω ∂P, ∃ y : ℤ,
        regFlat μ t b 0 s 0 ω = regStripCost μ t b 0 s 0 y ω := by
      filter_upwards [hopt] with ω hw
      exact ⟨ζ _, hw.2.2⟩
    let Xneg (ω : Config 1) := max 0 (-(X t s ω))
    have hmXneg : Measurable Xneg := measurable_const.max hmX.neg
    have htail (j : ℕ) : P {ω | (A * q) * ((j : ℝ) + 1) ^ 1 < Xneg ω} ≤
        ENNReal.ofReal (A * Real.exp (-a₁ * j)) := by
      let u : ℝ := j + 1
      have hu : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg j)
      have hd : 0 ≤ A * u * q := by positivity
      have he : (A * q) * ((j : ℝ) + 1) ^ 1 = A * u * q := by dsimp [u]; ring
      rw [he]
      refine (regMean_measure_negPart_le F hW P hP μ t b hs₂ haatt
        (div_nonneg ha₂.le hq.le) hd).trans (((hlow t ht s hs₁ 0).2 u hu).1.trans ?_)
      apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le)
      dsimp [u]
      linarith only [ha₁]
    have hneg := hmoment P hmXneg (fun _ => le_max_left _ _) (A * q) (by positivity) htail
    obtain ⟨hpos, hprob⟩ := htrial t ht s hs
    obtain ⟨hipos, hpos4⟩ := regMean_integral_pow_le_of_lintegral (measurable_const.max hmX)
      (fun _ => le_max_left _ _) 4 (show 0 ≤ Bpos * q ^ 4 by positivity) hpos
    obtain ⟨hineg, hneg4⟩ := regMean_integral_pow_le_of_lintegral hmXneg
      (fun _ => le_max_left _ _) 4 (show 0 ≤ Bneg * (A * q) ^ 4 by positivity) hneg
    have h4 : (∫ ω, X t s ω ^ 4 ∂P) ≤ B * q ^ 4 := by
      have he (ω : Config 1) : X t s ω ^ 4 = (max 0 (X t s ω)) ^ 4 + Xneg ω ^ 4 := by
        rcases le_total 0 (X t s ω) with h | h
        · simp only [Xneg, max_eq_right h, max_eq_left (neg_nonpos.mpr h), zero_pow (by decide : 4
          ≠ 0),
            add_zero]
        · change X t s ω ^ 4 = (max 0 (X t s ω)) ^ 4 + (max 0 (-(X t s ω))) ^ 4
          rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), neg_pow]
          norm_num
      simp_rw [he]
      rw [integral_add hipos hineg]
      have h := add_le_add hpos4 hneg4
      rw [mul_pow] at h
      dsimp [B]
      linarith only [h]
    have hLp : MemLp (X t s) 4 P := regMean_memLp_four hmX.aemeasurable (hi 4)
    have hmean := h_reg_integral_flat_nonneg_of_atom_lt_half F hexp hatom P hP μ hμ
      t (ht.trans (by norm_num)) 0 s 0 hwidth
    have hv := regMean_variance_lower P hmX (hLp.mono_exponent (by norm_num)) hmean
      (show 0 ≤ c / 2 by positivity) (show 0 ≤ c / 2 * q by positivity) hprob
    exact ⟨hLp, h4, (show V * q ^ 2 = (c / 2) * (c / 2 * q) ^ 2 by dsimp [V]; ring) ▸ hv,
      hmean⟩
  obtain ⟨k, hk, c₀, hc₀, hcouple⟩ := regMean_exists_mean_lower_of_coupling B V R β hB hV hR hβ
  refine ⟨c₀, B, hc₀, hB, N, hN, ?_⟩
  intro t ht s hs a a' x hw
  have hs₁ : 1 ≤ s := by omega
  have hs₂ := hN.trans hs
  have hks : s ≤ s * k := Nat.le_mul_of_pos_right _ (zero_lt_one.trans_le hk)
  have hksN := hs.trans hks
  obtain ⟨hLs, hs4, hsvar, _⟩ := horigin t ht s hs
  obtain ⟨hLks, hks4, _, hksmean⟩ := horigin t ht (s * k) hksN
  let b := deriv (slopeCost μ) t
  obtain ⟨Y, _, _, hZind, _, hZlaw, _, hgreedy⟩ :=
    exists_reg_greedy_strip_crossings_of_atom_lt_half F hexp hatom P hP μ hμ t b
      (ht.trans (by norm_num)) (reg_deriv_supporting_slope μ (hdiff t)) s hs₂
  let inc (j : ℕ) (ω : Config 1) :=
    ((regStripCost μ t b ((s : ℤ) * j) ((s : ℤ) * (j + 1))
      (Y j ω) (Y (j + 1) ω) ω).toReal, Y (j + 1) ω - Y j ω)
  let Z (j : ℕ) (ω : Config 1) := (inc j ω).1
  have hind : iIndepFun Z P := hZind.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hcomp : ∀ᵐ ω ∂P, X t (s * k) ω ≤ ∑ j ∈ Finset.range k, Z j ω := by
    filter_upwards [hgreedy] with ω hω
    simpa only [X, Nat.cast_mul] using (hω k hk).1
  have hspos : (0 : ℝ) < s := by exact_mod_cast (zero_lt_one.trans_le hs₁)
  have hkspos : (0 : ℝ) < (s * k : ℕ) := by exact_mod_cast (zero_lt_one.trans_le (hs₁.trans hks))
  have hq : 0 < scaleR μ s t := (Provider.scaleR_spec μ hspos t).1
  have hr : 0 < scaleR μ (s * k : ℕ) t := (Provider.scaleR_spec μ hkspos t).1
  have hratio := ((hpower t ht).2.2 s (s * k : ℕ) (by exact_mod_cast hs₁)
    (by exact_mod_cast hks)).2
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  rw [Nat.cast_mul, show (s : ℝ) * k / s = k by field_simp] at hratio
  have hm := hcouple P (X t s) (X t (s * k)) Z _ _ hq hr (by simpa only [Nat.cast_mul] using
    hratio) hLs hLks
    hZlaw hind hcomp hksmean hsvar hs4 hks4
  have hlaw := regMean_identDistrib_flat F P hP μ t b a a' x (zero_lt_one.trans_le hs₁) hw
  dsimp only
  constructor
  · rw [hlaw.integral_eq]
    exact hm
  · have hh := (hlaw.comp (measurable_id.pow_const 4)).integral_eq
    simp only [Function.comp_def, id_eq] at hh
    simp only [(show Even (4 : ℕ) by decide).pow_abs]
    rw [hh]
    exact hs4

end FPPLattice
