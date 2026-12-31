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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Lattice.RegInputs.Scale
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation

/-! # The prescribed-pair point test of regularity.tex, lines 273–277 -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem regLocal_point_sub_eq_pt2 (x y : Vertex 1) :
    point y - point x = pt2 ((y.1 : ℝ) - (x.1 : ℝ)) ((y.2 0 : ℝ) - (x.2 0 : ℝ)) := by
  rw [← point_sub]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact Int.cast_sub _ _
  · ext i
    fin_cases i
    exact Int.cast_sub _ _

theorem regLocal_norm_eq_slope (μ : PtNorm 1) (x y : Vertex 1)
    (h : 0 < (y.1 : ℝ) - (x.1 : ℝ)) :
    μ.val (point y - point x) = ((y.1 : ℝ) - (x.1 : ℝ)) *
      slopeCost μ (((y.2 0 : ℝ) - (x.2 0 : ℝ)) / ((y.1 : ℝ) - (x.1 : ℝ))) := by
  rw [regLocal_point_sub_eq_pt2]
  let n : ℝ := (y.1 : ℝ) - (x.1 : ℝ)
  let d : ℝ := (y.2 0 : ℝ) - (x.2 0 : ℝ)
  have he : pt2 n d = n • pt2 1 (d / n) := by
    have hprod (a b k : ℝ) : pt2 (k * a) (k * b) = k • pt2 a b := by
      apply WithLp.ofLp_injective
      apply Prod.ext <;> rfl
    rw [← hprod, mul_one]
    rw [mul_div_cancel₀ _ (ne_of_gt h)]
  change μ.val (pt2 n d) = n * slopeCost μ (d / n)
  rw [he, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos h]
  rfl

private theorem regLocal_point_translate {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (x y : Vertex 1) (K B : ℝ) :
    P {ω | K < |(passageTime ω x y : ℝ) - B|} =
      P {ω | K < |(passageTime ω 0 (y - x) : ℝ) - B|} := by
  let E := {ω : Config 1 | K < |(passageTime ω 0 (y - x) : ℝ) - B|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_passageTime_real 0 (y - x)).sub_const B))
  have he : translate x ⁻¹' E = {ω | K < |(passageTime ω x y : ℝ) - B|} := by
    ext ω
    simp [E, passageTime_translate]
  rw [← he]
  exact (IsIIDWeights.measurePreserving_translate hP x).measure_preimage hE.nullMeasurableSet

private theorem regLocal_short_pair (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : Vertex 1, x ≠ y → ‖point y - point x‖ ≤ L →
      ∀ v : ℝ, 1 ≤ v →
        P {ω | B * v ^ 2 < |(passageTime ω x y : ℝ) - μ.val (point y - point x)|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  obtain ⟨C, hC, htail⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨K, hK, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  have hl : 0 ≤ Real.log (2 + L) := Real.log_nonneg (by linarith)
  refine ⟨C * (Real.sqrt L + 1) + K * Real.sqrt L * Real.log (2 + L),
    by positivity, fun x y hxy hxyL v hv => ?_⟩
  let R := ‖point y - point x‖
  let E := ∫ ω, (passageTime ω x y : ℝ) ∂P
  obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ x y hxy
  have hm : |E - μ.val (point y - point x)| ≤ K * Real.sqrt L * Real.log (2 + L) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    refine (sub_le_iff_le_add'.2 hhi).trans ?_
    have hlog : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by dsimp [R]; linarith [norm_nonneg (point
      y - point x)])
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxyL) hK.le)
      (Real.log_le_log (by positivity) (add_le_add_right hxyL 2)) hlog (by positivity)
  have hv2 : v ≤ v ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤
    v by linarith)]
  have hs : Real.sqrt (R * v) ≤ Real.sqrt L * v := by
    rw [Real.sqrt_mul (norm_nonneg _)]
    gcongr
    exact (Real.sqrt_le_iff).2 ⟨by linarith, hv2⟩
  refine (measure_mono ?_).trans (htail P hP x y hxy v hv)
  intro ω hω
  change _ < |(passageTime ω x y : ℝ) - E|
  change _ < |(passageTime ω x y : ℝ) - μ.val (point y - point x)| at hω
  have htriangle := abs_sub_le (passageTime ω x y : ℝ) E (μ.val (point y - point x))
  have hconc : C * (Real.sqrt (R * v) + v) ≤ C * (Real.sqrt L + 1) * v ^ 2 := by
    calc _ ≤ C * (Real.sqrt L * v + v) := by gcongr
      _ = C * (Real.sqrt L + 1) * v := by ring
      _ ≤ _ := by gcongr
  have hmean' : K * Real.sqrt L * Real.log (2 + L) ≤
      K * Real.sqrt L * Real.log (2 + L) * v ^ 2 := by
    have := Real.log_nonneg (show 1 ≤ 2 + L by linarith)
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  rw [add_mul] at hω
  linarith
theorem reg_measure_point_test_of_atom_lt_half_of_inputs
    (h_reg_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C ξ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
      ∀ t : ℝ, |t| ≤ 2 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
        c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t ∧
        scaleR μ s t ≤ C * s ^ ((1 : ℝ) / 2 - ξ))
    (h_reg_passageTime_scaleR_bounds_wide_chart : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x y : Vertex 1, let r := ((y.1 : ℝ) - (x.1 : ℝ)) / m
      0 < r → r ≤ 10 → |(y.2 0 : ℝ) - (x.2 0 : ℝ)| ≤ (2 : ℝ) * m * r →
      ∀ v : ℝ, 1 ≤ v →
        let Q := scaleR μ m t
        P {ω | C * v ^ 2 * (r ^ (1 / 10 : ℝ) + Real.sqrt (|regTransverse t x y| / Q ^ 2)) * Q <
          |(passageTime ω x y : ℝ) - μ.val (point y - point x)|} ≤ ENNReal.ofReal (Real.exp (-v)) :=
            by
  obtain ⟨c, K, ξ, hc, _, _, _, hscale⟩ :=
    h_reg_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ
  obtain ⟨d, C, hd, hC, n₀, hprior⟩ :=
    h_reg_passageTime_scaleR_bounds_wide_chart F hexp hatom P hP μ hμ
  obtain ⟨J, hJ, hshift⟩ := reg_scaleR_shift μ
  obtain ⟨B, hB, hshort⟩ :=
    regLocal_short_pair F (assumptionW_of_atom_lt_half F hexp hatom) P hP μ hμ
      (3 * (n₀ : ℝ)) (by positivity)
  let H := max c⁻¹ (Real.sqrt 10)
  let A := max (B / c) (C * J * max H 1)
  refine ⟨A, (div_pos hB hc).trans_le (le_max_left _ _), ?_⟩
  intro m hm t ht x y r hr hr₁₀ hs v hv q
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmpos : (0 : ℝ) < m := by linarith
  let n := (y.1 - x.1).toNat
  let z : ℤ := y.2 0 - x.2 0
  have hmr : (m : ℝ) * r = (y.1 : ℝ) - (x.1 : ℝ) := by
    dsimp [r]
    field_simp
  have hdx : 0 < (y.1 : ℝ) - (x.1 : ℝ) := hmr ▸ mul_pos hmpos hr
  have hi : 0 < y.1 - x.1 := by exact_mod_cast hdx
  have hn : (n : ℤ) = y.1 - x.1 := Int.toNat_of_nonneg hi.le
  have hnR : (n : ℝ) = (m : ℝ) * r := by rw [hmr]; exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have htn : |t| ≤ 2 := ht.trans (by norm_num)
  let u := (z : ℝ) / n
  have hz : (z : ℝ) = (y.2 0 : ℝ) - (x.2 0 : ℝ) := Int.cast_sub _ _
  have hus : |u| ≤ 2 := by
    rw [show |u| = |(z : ℝ)| / n by simp [u, abs_div]]
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < n)).2
    rw [hz, hnR]
    nlinarith only [hs]
  have hq : 0 < q := (mul_pos hc (Real.rpow_pos_of_pos hmpos _)).trans_le
    (hscale t htn 1 m le_rfl hm').2.2.1
  have hqmin : c ≤ r ^ (1 / 10 : ℝ) * q := by
    have h₁ := (hscale t htn 1 m le_rfl hm').2.2.1
    have hp : (m : ℝ) ^ (1 / 10 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)
    have h₂ : c * (m : ℝ) ^ (1 / 10 : ℝ) ≤ q :=
      (mul_le_mul_of_nonneg_left hp hc.le).trans h₁
    have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hr.le (1 / 10))
    have h₄ : 1 ≤ ((m : ℝ) * r) ^ (1 / 10 : ℝ) := by
      rw [← hnR]
      exact Real.one_le_rpow hn1 (by norm_num)
    rw [Real.mul_rpow hmpos.le hr.le] at h₄
    calc c ≤ c * ((m : ℝ) ^ (1 / 10 : ℝ) * r ^ (1 / 10 : ℝ)) :=
          le_mul_of_one_le_right hc.le h₄
      _ = r ^ (1 / 10 : ℝ) * (c * (m : ℝ) ^ (1 / 10 : ℝ)) := by ring
      _ ≤ _ := h₃
  have hnorm : μ.val (point y - point x) = n * slopeCost μ u := by
    rw [regLocal_norm_eq_slope μ x y hdx, ← hmr, ← hnR, ← hz]
  have hv₀ : 0 ≤ v ^ 2 := sq_nonneg _
  by_cases hlarge : n₀ ≤ n
  · have hround : round ((n : ℝ) * u) = z := by
      rw [show (n : ℝ) * u = z by dsimp [u]; field_simp]
      exact round_intCast _
    have hvtx : y - x = vtx n z := by
      apply Prod.ext hn.symm
      funext i
      have hi' : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    have hnq : scaleR μ n t ≤ H * (r ^ (1 / 10 : ℝ) * q) := by
      by_cases hr1 : r ≤ 1
      · have hnm : (n : ℝ) ≤ m := by
          rw [hnR]
          nlinarith only [mul_le_mul_of_nonneg_left hr1 hmpos.le]
        have h := (hscale t htn n m hn1 hnm).1
        have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr.le (1 / 10 : ℝ))
        have hcancel : r ^ (1 / 10 : ℝ) * (c * ((m : ℝ) / n) ^ (1 / 10 : ℝ)) = c := by
          rw [mul_left_comm, ← Real.mul_rpow hr.le (by positivity)]
          rw [show r * ((m : ℝ) / n) = 1 by rw [hnR]; field_simp, Real.one_rpow, mul_one]
        rw [← mul_assoc, hcancel] at hmul
        calc _ ≤ c⁻¹ * (r ^ (1 / 10 : ℝ) * q) := by
                apply (le_inv_mul_iff₀ hc).2
                simpa [mul_comm] using hmul
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · have hnmr : (n : ℝ) / m = r := by rw [hnR]; field_simp
        have hnm : (m : ℝ) ≤ n := by
          have hl := (le_div_iff₀ hmpos).1 (show 1 ≤ (n : ℝ) / m by
            rw [hnmr]
            exact le_of_not_ge hr1)
          simpa using hl
        have h := (hscale t htn m n hm' hnm).2.1
        rw [hnmr] at h
        refine h.trans ?_
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hq.le
        calc Real.sqrt r ≤ Real.sqrt 10 := Real.sqrt_le_sqrt hr₁₀
          _ ≤ H := le_max_right _ _
          _ ≤ _ := le_mul_of_one_le_right (by dsimp [H]; positivity)
                (Real.one_le_rpow (le_of_not_ge hr1) (by norm_num))
    have htrans : (n : ℝ) * |u - t| = |regTransverse t x y| := by
      rw [← abs_of_pos (show (0 : ℝ) < n by linarith), ← abs_mul]
      congr 1
      dsimp [u, regTransverse]
      rw [← hmr, ← hnR, ← hz]
      field_simp
    have hsq : Real.sqrt (|regTransverse t x y| / q ^ 2) * q =
        Real.sqrt |regTransverse t x y| := by
      rw [Real.sqrt_div (abs_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hq]
      field_simp
    have hsize : C * v ^ 2 * scaleR μ n u ≤
        A * v ^ 2 * (r ^ (1 / 10 : ℝ) + Real.sqrt (|regTransverse t x y| / q ^ 2)) * q := by
      have h := hshift t u htn hus n hn1
      rw [htrans] at h
      calc _ ≤ C * v ^ 2 * (J * (scaleR μ n t + Real.sqrt |regTransverse t x y|)) := by gcongr
        _ ≤ C * J * v ^ 2 * (H * (r ^ (1 / 10 : ℝ) * q) +
              Real.sqrt |regTransverse t x y|) := by
          calc
            _ = C * J * v ^ 2 * (scaleR μ n t + Real.sqrt |regTransverse t x y|) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hnq _) (by positivity)
        _ ≤ C * J * v ^ 2 * (max H 1 *
              (r ^ (1 / 10 : ℝ) * q + Real.sqrt |regTransverse t x y|)) := by
          gcongr
          rw [mul_add]
          exact add_le_add (by gcongr; exact le_max_left _ _) (by
            exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_right _ _))
        _ = (C * J * max H 1) * v ^ 2 *
              (r ^ (1 / 10 : ℝ) + Real.sqrt (|regTransverse t x y| / q ^ 2)) * q := by
          have hfactor : (r ^ (1 / 10 : ℝ) + Real.sqrt (|regTransverse t x y| / q ^ 2)) * q =
              r ^ (1 / 10 : ℝ) * q + Real.sqrt |regTransverse t x y| := by rw [add_mul, hsq]
          rw [mul_assoc (_ * v ^ 2), hfactor]
          ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    rw [hnorm, regLocal_point_translate hP, hvtx, ← hround]
    refine (measure_mono ?_).trans ((hprior u hus n hlarge).2.2.2.1 v hv)
    intro ω hω
    exact hsize.trans_lt hω
  · have hxy : x ≠ y := by rintro rfl; simp at hdx
    have hlen : ‖point y - point x‖ ≤ 3 * (n₀ : ℝ) := by
      have hh : ‖point (y - x)‖ ^ 2 = (n : ℝ) ^ 2 + (z : ℝ) ^ 2 := by
        rw [norm_point_sq, PiLp.norm_sq_eq_of_L2]
        have hn' : (n : ℝ) = (y.1 : ℝ) - (x.1 : ℝ) := hnR.trans hmr
        simp [transversePoint, Real.norm_eq_abs, sq_abs, hn', z]
      have hzn : |(z : ℝ)| ≤ 2 * n := by rw [hz, hnR]; nlinarith only [hs]
      have hzn₂ := pow_le_pow_left₀ (abs_nonneg _) hzn 2
      rw [sq_abs] at hzn₂
      rw [← point_sub]
      have hn₀ : (n : ℝ) ≤ n₀ := by exact_mod_cast (show n ≤ n₀ by omega)
      have hnorm' : ‖point (y - x)‖ ≤ 3 * (n : ℝ) := by
        apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
        nlinarith only [hh, hzn₂, sq_nonneg (n : ℝ)]
      exact hnorm'.trans (mul_le_mul_of_nonneg_left hn₀ (by norm_num))
    refine (measure_mono ?_).trans (hshort x y hxy hlen v hv)
    intro ω hω
    change _ < |(passageTime ω x y : ℝ) - μ.val (point y - point x)| at hω ⊢
    apply lt_of_le_of_lt _ hω
    calc B * v ^ 2 = (B / c) * v ^ 2 * c := by field_simp
      _ ≤ A * v ^ 2 * (r ^ (1 / 10 : ℝ) * q) := by
        gcongr
        exact le_max_left _ _
      _ ≤ _ := by
        rw [← mul_assoc (A * v ^ 2)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))
            (by dsimp [A]; positivity)) hq.le

end FPPLattice
