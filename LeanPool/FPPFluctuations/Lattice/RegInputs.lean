/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegInputs.Scale
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Order.Group.Lattice
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.ScPair.Symmetry
import LeanPool.FPPFluctuations.Lattice.Symm

/-!
# Passage-time estimates in the wider chart

At a steep slope, swap the signed integer coordinates of the endpoint. The
reciprocal slope recovers the original first coordinate by rounding. The
variance transfers through equality in law, and the two centered tails absorb
the rounding error using the intrinsic lower bound on the scale.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- Use the magnitude of the signed rounded coordinate, including at a half-integer tie. -/
private theorem reg_round_reciprocal {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < |t|) (ht₂ : |t| ≤ 2) :
    let m := (round ((n : ℝ) * t)).natAbs
    n ≤ m ∧ (m : ℝ) ≤ 3 * n ∧
      |(m : ℝ) - n * (|t|)| ≤ 1 / 2 ∧ round ((m : ℝ) * |t|⁻¹) = (n : ℤ) := by
  dsimp only
  let m := (round ((n : ℝ) * t)).natAbs
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have herr : |(m : ℝ) - n * (|t|)| ≤ 1 / 2 := by
    rw [show m = (round ((n : ℝ) * t)).natAbs from rfl, scPair_cast_natAbs]
    rw [show (n : ℝ) * |t| = |(n : ℝ) * t| by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le (abs_sub_round _))
  have hlo : (n : ℝ) ≤ (n : ℝ) * |t| := le_mul_of_one_le_right (by positivity) ht.le
  have hnm : n ≤ m := by
    have h : (n : ℝ) < (m : ℝ) + 1 := by linarith only [hlo, (abs_le.mp herr).1]
    have h' : n < m + 1 := by exact_mod_cast h
    omega
  have hround : round ((m : ℝ) * |t|⁻¹) = (n : ℤ) := by
    have htpos := zero_lt_one.trans ht
    have heq : (m : ℝ) * |t|⁻¹ - n = ((m : ℝ) - n * |t|) / |t| := by
      field_simp
    have hlt : |(m : ℝ) * |t|⁻¹ - n| < 1 / 2 := by
      rw [heq, abs_div, abs_of_pos htpos, div_lt_iff₀ htpos]
      linarith only [herr, ht]
    have hbounds := abs_lt.mp hlt
    apply round_eq_iff.mpr
    rw [Int.cast_natCast]
    exact ⟨by linarith only [hbounds.1], by linarith only [hbounds.2]⟩
  refine ⟨hnm, ?_, herr, hround⟩
  linarith only [(abs_le.mp herr).2, hnR,
    mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg (α := ℝ) n)]

private theorem reg_narrow_chart {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    {K : ℝ} (hK : 1 ≤ K)
    (hrec : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ 2 → ∀ s : ℝ, 1 ≤ s →
      scaleR μ s (|t|⁻¹) ≤ K * scaleR μ s t ∧ scaleR μ s t ≤ K * scaleR μ s (|t|⁻¹))
    (D : ℝ) (hD : 0 ≤ D)
    (hcost : ∀ u : ℝ, |u| ≤ 1 → slopeCost μ u ≤ D)
    (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : |t| ≤ 2) :
    ∃ (m : ℕ) (u : ℝ), n ≤ m ∧ |u| ≤ 1 ∧
      IdentDistrib
        (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ))
        (fun ω => (passageTime ω 0 (vtx m (round ((m : ℝ) * u))) : ℝ)) P P ∧
      |(n : ℝ) * slopeCost μ t - (m : ℝ) * slopeCost μ u| ≤ D ∧
      scaleR μ m u ≤ (2 * K) * scaleR μ n t ∧ scaleR μ n t ≤ (2 * K) * scaleR μ m u := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hnR
  by_cases ht₁ : |t| ≤ 1
  · have hscale := le_mul_of_one_le_left (Provider.scaleR_spec μ hnpos t).1.le
      (show 1 ≤ 2 * K by linarith only [hK])
    refine ⟨n, t, le_rfl, ht₁, IdentDistrib.refl ?_, ?_, hscale, hscale⟩
    · exact (measurable_passageTime_real _ _).aemeasurable
    · simpa only [sub_self, abs_zero] using hD
  have ht₁' : 1 < |t| := lt_of_not_ge ht₁
  let m := (round ((n : ℝ) * t)).natAbs
  let u := |t|⁻¹
  obtain ⟨hnm, hm, herr, hround⟩ := reg_round_reciprocal hn ht₁' ht
  change n ≤ m at hnm
  change (m : ℝ) ≤ 3 * n at hm
  change |(m : ℝ) - n * (|t|)| ≤ 1 / 2 at herr
  change round ((m : ℝ) * u) = (n : ℤ) at hround
  have hu : |u| ≤ 1 := by
    rw [show u = |t|⁻¹ from rfl, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg t))]
    exact inv_le_one_of_one_le₀ ht₁'.le
  have hlaw : IdentDistrib
      (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ))
      (fun ω => (passageTime ω 0 (vtx m (round ((m : ℝ) * u))) : ℝ)) P P := by
    rw [hround]
    exact (scPair_identDistrib_swap hP n (round ((n : ℝ) * t))).symm.comp measurable_coe_nnreal_real
  have hcenter : |(n : ℝ) * slopeCost μ t - (m : ℝ) * slopeCost μ u| ≤ D := by
    have heq : slopeCost μ t = |t| * slopeCost μ u := by
      rcases le_total 0 t with ht₀ | ht₀
      · simpa only [u, abs_of_nonneg ht₀] using
          slopeCost_eq_abs_mul_slopeCost_inv μ hswap hrefl (abs_pos.mp (zero_lt_one.trans ht₁'))
      · have htt : t < 0 := lt_of_le_of_ne ht₀ (abs_pos.mp (zero_lt_one.trans ht₁'))
        have hrefl' : slopeCost μ t⁻¹ = slopeCost μ u := by
          change μ.val (pt2 1 t⁻¹) = μ.val (pt2 1 |t|⁻¹)
          rw [abs_of_neg htt, inv_neg]
          exact hrefl 1 _
        rw [slopeCost_eq_abs_mul_slopeCost_inv μ hswap hrefl
          (abs_pos.mp (zero_lt_one.trans ht₁')), hrefl']
    have hcost₀ : 0 ≤ slopeCost μ u := apply_nonneg _ _
    rw [heq, ← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg hcost₀, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right (herr.trans (by norm_num)) hcost₀).trans
      ((one_mul _).trans_le (hcost u hu))
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  obtain ⟨hforward, hreverse⟩ := hrec t ht₁'.le ht n hnR
  have hsqrt : Real.sqrt ((m : ℝ) / n) ≤ 2 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, (div_le_iff₀ hnpos).2 (by linarith only [hm, hnpos])⟩
  refine ⟨m, u, hnm, hu, hlaw, hcenter, ?_, ?_⟩
  · calc
      scaleR μ m u ≤ Real.sqrt ((m : ℝ) / n) * scaleR μ n u :=
        scaleR_le_sqrt_mul μ hnpos hnmR u
      _ ≤ 2 * scaleR μ n u := mul_le_mul_of_nonneg_right hsqrt (Provider.scaleR_spec μ hnpos u).1.le
      _ ≤ 2 * (K * scaleR μ n t) := mul_le_mul_of_nonneg_left hforward (by norm_num)
      _ = (2 * K) * scaleR μ n t := (mul_assoc ..).symm
  · calc
      scaleR μ n t ≤ K * scaleR μ n u := hreverse
      _ ≤ K * scaleR μ m u :=
        mul_le_mul_of_nonneg_left (scaleR_mono μ hnpos hnmR u) (zero_le_one.trans hK)
      _ ≤ (2 * K) * scaleR μ m u := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left
          (mul_nonneg (zero_le_one.trans hK) (Provider.scaleR_spec μ (hnpos.trans_le hnmR) u).1.le)
          (by norm_num)

/-- The intrinsic passage-time bounds extend uniformly to slopes of magnitude up to two. -/
theorem reg_passageTime_scaleR_bounds_wide_chart_of_inputs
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
    (h_int_scaleR_growth_and_isC1HolderOnCircle : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : F {minWeight F} < 1 / 2)
          (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          IsC1HolderOnCircle μ (1 / 2) ∧
            ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
              c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
              scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
              c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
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
            n * slopeCost μ t - c * scaleR μ n t} := by
  obtain ⟨c₀, C₀, hc₀, hC₀, n₀, hbounds⟩ :=
    h_passageTime_scaleR_bounds_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨q, hq, hgrowth⟩ :=
    (h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ).2
  obtain ⟨K, hK, hrec⟩ := reg_scaleR_reciprocal F hexp hatom P hP μ hμ
  let L : ℝ := 2 * K
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hK]
  have hLpos := zero_lt_one.trans_le hL
  let c : ℝ := (c₀ / 2) / L
  let C : ℝ := (C₀ + c₀) * L
  have hc : 0 < c := div_pos (half_pos hc₀) hLpos
  have hC : 0 < C := mul_pos (add_pos hC₀ hc₀) hLpos
  have hcL : c * L = c₀ / 2 := div_mul_cancel₀ _ hLpos.ne'
  have hc_le : c ≤ c₀ := calc
    c ≤ c * L := le_mul_of_one_le_right hc.le hL
    _ = c₀ / 2 := hcL
    _ ≤ c₀ := half_le_self hc₀.le
  let D := slopeCost μ 0 + μ.val (pt2 0 1)
  have hV : 0 ≤ μ.val (pt2 0 1) := apply_nonneg _ _
  have hD : 0 ≤ D := add_nonneg (apply_nonneg _ _) hV
  have hcost (u : ℝ) (hu : |u| ≤ 1) : slopeCost μ u ≤ D := by
    have h := (le_abs_self (slopeCost μ u - slopeCost μ 0)).trans (abs_slopeCost_sub_le μ u 0)
    rw [sub_zero] at h
    have hmul := (mul_le_mul_of_nonneg_left hu hV).trans_eq (mul_one _)
    change slopeCost μ u ≤ slopeCost μ 0 + μ.val (pt2 0 1)
    linarith only [h, hmul]
  have hqpos : 0 < (c₀ / 2) * q := mul_pos (half_pos hc₀) hq
  have htend : Tendsto (fun s : ℝ => s ^ (1 / 4 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (htend.eventually (eventually_ge_atTop (D / ((c₀ / 2) * q))))
  refine ⟨c, C, hc, hC, max 1 (max n₀ ⌈N⌉₊), ?_⟩
  intro t ht n hn
  have hn₁ : 1 ≤ n := (le_max_left ..).trans hn
  obtain ⟨m, u, hnm, hu, hlaw, hcenter, hscale₁, hscale₂⟩ :=
    reg_narrow_chart hP μ (timeConstant_swap F P hP μ hμ) (timeConstant_refl F P hP μ hμ)
      hK hrec D hD hcost n hn₁ t ht
  have hm₀ : n₀ ≤ m := ((le_max_left n₀ ⌈N⌉₊).trans ((le_max_right ..).trans hn)).trans hnm
  have hmN : N ≤ (m : ℝ) := (Nat.le_ceil N).trans
    (Nat.cast_le.mpr (((le_max_right n₀ ⌈N⌉₊).trans ((le_max_right ..).trans hn)).trans hnm))
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hn₁.trans hnm
  have hnpos : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans_le hn₁
  have hmpos := zero_lt_one.trans_le hm₁
  let X := fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)
  let Y := fun ω => (passageTime ω 0 (vtx m (round ((m : ℝ) * u))) : ℝ)
  let A := (n : ℝ) * slopeCost μ t
  let B := (m : ℝ) * slopeCost μ u
  let R := scaleR μ n t
  let S := scaleR μ m u
  change IdentDistrib X Y P P at hlaw
  change |A - B| ≤ D at hcenter
  change S ≤ L * R at hscale₁
  change R ≤ L * S at hscale₂
  have hR : 0 ≤ R := (Provider.scaleR_spec μ hnpos t).1.le
  have hS : 0 ≤ S := (Provider.scaleR_spec μ hmpos u).1.le
  obtain ⟨_, hvar₁, hvar₂, htail, hneg⟩ := hbounds u hu m hm₀
  change ENNReal.ofReal ((c₀ * S) ^ 2) ≤ evariance Y P at hvar₁
  change evariance Y P ≤ ENNReal.ofReal ((C₀ * S) ^ 2) at hvar₂
  change (∀ x : ℝ, 1 ≤ x →
    P {ω | C₀ * x ^ 2 * S < |Y ω - B|} ≤ ENNReal.ofReal (Real.exp (-x))) at htail
  change ENNReal.ofReal c₀ ≤ P {ω | Y ω < B - c₀ * S} at hneg
  have hsmall : c * R ≤ (c₀ / 2) * S := calc
    c * R ≤ c * (L * S) := mul_le_mul_of_nonneg_left hscale₂ hc.le
    _ = (c₀ / 2) * S := by rw [← mul_assoc, hcL]
  have herror : D ≤ (c₀ / 2) * S := calc
    D ≤ ((c₀ / 2) * q) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hqpos).mp (hN m hmN)
    _ = (c₀ / 2) * (q * (m : ℝ) ^ (1 / 4 : ℝ)) := mul_assoc ..
    _ ≤ (c₀ / 2) * S := mul_le_mul_of_nonneg_left
      (hgrowth u hu m m hm₁ le_rfl).2.2 (half_pos hc₀).le
  refine ⟨hlaw.aemeasurable_fst, ?_, ?_, ?_, ?_⟩
  · change ENNReal.ofReal ((c * R) ^ 2) ≤ evariance X P
    rw [hlaw.evariance_eq]
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hc.le hR) ?_ 2)).trans hvar₁
    exact hsmall.trans (mul_le_mul_of_nonneg_right (half_le_self hc₀.le) hS)
  · change evariance X P ≤ ENNReal.ofReal ((C * R) ^ 2)
    rw [hlaw.evariance_eq]
    refine hvar₂.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hC₀.le hS) ?_ 2))
    calc
      C₀ * S ≤ C₀ * (L * R) := mul_le_mul_of_nonneg_left hscale₁ hC₀.le
      _ ≤ (C₀ + c₀) * (L * R) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc₀.le) (mul_nonneg hLpos.le hR)
      _ = C * R := (mul_assoc ..).symm
  · intro x hx
    change P {ω | C * x ^ 2 * R < |X ω - A|} ≤ ENNReal.ofReal (Real.exp (-x))
    have hset : MeasurableSet ((fun y : ℝ => |y - A|) ⁻¹' Ioi (C * x ^ 2 * R)) :=
      (measurable_id.sub_const A).abs measurableSet_Ioi
    rw [show P {ω | C * x ^ 2 * R < |X ω - A|} = P {ω | C * x ^ 2 * R < |Y ω - A|} from
      hlaw.measure_mem_eq hset]
    have hcomp : C₀ * x ^ 2 * S + D ≤ C * x ^ 2 * R := by
      have hx₂ : 1 ≤ x ^ 2 := by nlinarith only [hx, sq_nonneg (x - 1)]
      have hpaid : D ≤ c₀ * x ^ 2 * S := by
        apply herror.trans
        apply mul_le_mul_of_nonneg_right _ hS
        calc
          c₀ / 2 ≤ c₀ := half_le_self hc₀.le
          _ ≤ c₀ * x ^ 2 := le_mul_of_one_le_right hc₀.le hx₂
      calc
        C₀ * x ^ 2 * S + D ≤ C₀ * x ^ 2 * S + c₀ * x ^ 2 * S :=
          add_le_add_right hpaid _
        _ = ((C₀ + c₀) * x ^ 2) * S := by ring
        _ ≤ ((C₀ + c₀) * x ^ 2) * (L * R) :=
          mul_le_mul_of_nonneg_left hscale₁ (by positivity)
        _ = C * x ^ 2 * R := by dsimp [C]; ring
    refine (measure_mono ?_).trans (htail x hx)
    intro ω hω
    change C * x ^ 2 * R < |Y ω - A| at hω
    change C₀ * x ^ 2 * S < |Y ω - B|
    have htriangle := (abs_sub_le (Y ω) B A).trans
      (add_le_add_right ((abs_sub_comm B A).trans_le hcenter) _)
    linarith only [htriangle, hω, hcomp]
  · change ENNReal.ofReal c ≤ P {ω | X ω < A - c * R}
    rw [show P {ω | X ω < A - c * R} = P {ω | Y ω < A - c * R} from
      hlaw.measure_mem_eq (measurableSet_Iio (a := A - c * R))]
    refine (ENNReal.ofReal_le_ofReal hc_le).trans (hneg.trans (measure_mono ?_))
    intro ω hω
    change Y ω < B - c₀ * S at hω
    change Y ω < A - c * R
    have hdist : B - A ≤ D := (le_abs_self _).trans ((abs_sub_comm B A).trans_le hcenter)
    linarith only [hω, hsmall, herror, hdist]

end FPPLattice
