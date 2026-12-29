/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Inputs.IntegralPassageTimeLeTimeConstantAdd
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Ordinary tails, trial amplitudes and the scales at a failed trial

The classical estimate supplies the admissible trial in pl:850 and the upper
bound at a failure in pl:878. Amplitude dilation gives infimum attainment.
-/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

theorem upperTailAt_mono (P : Measure (Config 1)) (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) {s : ℕ}
    (hs : 1 ≤ s) {a a' : ℝ} (ha : 0 < a) (haa' : a ≤ a') (h : UpperTailAt P μ ρ s a) :
    UpperTailAt P μ ρ s a' := by
  intro y hy x hx
  have hx₀ := zero_lt_one.trans_le hx
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hB := envelopeB_mono_amplitude μ hρ (mul_pos ha hx₀)
    (mul_le_mul_of_nonneg_right haa' hx₀.le) hs' ((y : ℝ) / s)
  exact (measure_mono fun _ hω => hB.trans_lt hω).trans (h y hy x hx)

open CurvatureVariance.Infra.FPP

private theorem upper_record_norm_point_vtx_le (s : ℕ) (y : ℤ)
    (hy : |(y : ℝ)| ≤ 2 * s) : ‖point (vtx s y)‖ ≤ 3 * s := by
  have hsq : ‖point (vtx s y)‖ ^ 2 = (s : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    rw [norm_point_sq, PiLp.norm_sq_eq_of_L2]
    simp [vtx, transversePoint, Real.norm_eq_abs, sq_abs]
  have hysq : (y : ℝ) ^ 2 ≤ (2 * s) ^ 2 := by
    rw [← sq_abs (y : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  nlinarith only [hsq, hysq, hs, norm_nonneg (point (vtx s y))]

private theorem upper_record_log_one_le {s : ℝ} (hs : 1 ≤ s) : 1 ≤ Real.log (2 + s) := by
  have hratio : 1 ≤ 2 * (1 + s) / (1 + s + 2) :=
    (le_div_iff₀ (by linarith)).2 (by linarith)
  simpa only [show 1 + (1 + s) = 2 + s by ring] using
    hratio.trans (Real.le_log_one_add_of_nonneg (show 0 ≤ 1 + s by linarith))

private theorem upper_record_amplitude_sq (C ρ s x : ℝ) (hs : 0 < s) (hlog : 0 ≤ Real.log (2 + s)) :
    (C * s ^ ((1 : ℝ) / 4 - ρ / 2) * Real.sqrt (Real.log (2 + s)) * x) ^ 2 * s ^ ρ =
      C ^ 2 * (Real.sqrt s * Real.log (2 + s) * x ^ 2) := by
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog]
  have hp : (s ^ ((1 : ℝ) / 4 - ρ / 2)) ^ 2 * s ^ ρ = Real.sqrt s := by
    rw [← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_add hs, Real.sqrt_eq_rpow]
    congr 1
    ring
  rw [← hp]
  ring

private theorem upperTailAt_sInf (P : Measure (Config 1)) (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ)
    {s : ℕ} (hs : 1 ≤ s) (hne : {a : ℝ | 1 ≤ a ∧ UpperTailAt P μ ρ s a}.Nonempty) :
    UpperTailAt P μ ρ s (upperTailParam P μ ρ s) := by
  let A := upperTailParam P μ ρ s
  have hA : 1 ≤ A := le_csInf hne fun _ ha => ha.1
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  let a (k : ℕ) := A + 1 / ((k : ℝ) + 1)
  have hAa (k : ℕ) : A < a k := lt_add_of_pos_right _ (by positivity)
  have ha (k : ℕ) : UpperTailAt P μ ρ s (a k) := by
    obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt hne (hAa k)
    exact upperTailAt_mono P μ hρ hs (zero_lt_one.trans_le hb.1) hba.le hb.2
  have haLim : Tendsto a atTop (𝓝 A) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have haAnti : Antitone a := by
    intro i j hij
    dsimp [a]
    gcongr
  intro y hy x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  let q (b : ℝ) := envelopeB μ ρ (b * x) s ((y : ℝ) / s)
  let X (ω : Config 1) := |(passageTime ω 0 (vtx s y) : ℝ) - s * slopeCost μ ((y : ℝ) / s)|
  let bad (k : ℕ) := {ω | q (a k) < X ω}
  have hB (k : ℕ) : q (a k) ≤ (a k / A) ^ 2 * q A := by
    have hb : 1 ≤ a k / A := (le_div_iff₀ hA₀).2 (by simpa only [one_mul] using (hAa k).le)
    have h := (envelopeB_amplitude μ hρ (mul_pos hA₀ hx₀) hs' hb ((y : ℝ) / s)).2
    rw [← mul_assoc, div_mul_cancel₀ _ hA₀.ne'] at h
    exact h
  have hlim : Tendsto (fun k => (a k / A) ^ 2 * q A) atTop (𝓝 (q A)) := by
    simpa only [div_self hA₀.ne', one_pow, one_mul] using
      ((haLim.div_const A).pow 2).mul_const (q A)
  have hmono : Monotone bad := by
    intro i j hij ω hω
    have h := envelopeB_mono_amplitude μ hρ (mul_pos (hA₀.trans (hAa j)) hx₀)
      (mul_le_mul_of_nonneg_right (haAnti hij) hx₀.le) hs' ((y : ℝ) / s)
    exact h.trans_lt hω
  have hsub : {ω | q A < X ω} ⊆ ⋃ k, bad k := by
    intro ω hω
    have hω' : q A < X ω := hω
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hω')).exists
    exact mem_iUnion.mpr ⟨k, (hB k).trans_lt hk⟩
  change P {ω | q A < X ω} ≤ _
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le fun k => ha k y hy x hx

private theorem upper_record_ordinary (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (y : ℤ) (x : ℝ), 1 ≤ n → |(y : ℝ)| ≤ n → 1 ≤ x →
      P {ω | K * (Real.sqrt (n * Real.log (2 + n)) + Real.sqrt (n * x) + x) <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨A, hA, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hF.assumptionW
  obtain ⟨D, hD, hmean⟩ := CurvatureVariance.integral_passageTime_le_timeConstant_add
    le_rfl F hF.assumptionW
  obtain ⟨E, hE, hmeanUnit⟩ := integral_passageTime_sub_timeConstant_bounds F hF.assumptionW
  let K := max (3 * D + E * Real.log 3) (2 * A)
  have hK : 0 < K := (mul_pos two_pos hA).trans_le (le_max_right _ _)
  refine ⟨K, hK, fun n y x hn hy hx => ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_le_one.trans hn'
  have hx₀ := zero_le_one.trans hx
  have hv : (0 : Vertex 1) ≠ vtx n y := by
    intro he
    have hz : (0 : ℤ) = n := congrArg Prod.fst he
    have hz' : n = 0 := by exact_mod_cast hz.symm
    omega
  let r := ‖point (vtx n y)‖
  let m := ∫ ω, (passageTime ω 0 (vtx n y) : ℝ) ∂P
  let g := (n : ℝ) * slopeCost μ ((y : ℝ) / n)
  let a := Real.sqrt (n * Real.log (2 + n))
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hr : r ≤ 3 * n := upper_record_norm_point_vtx_le n y (by linarith only [hy, hn'])
  have hlog := upper_record_log_one_le hn'
  have ha : 1 ≤ a := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (one_le_mul_of_one_le_of_one_le hn' hlog)
  have hcenter : μ.val (point (vtx n y)) = g := norm_point_vtx_eq_mul_slopeCost μ n hn y
  have hbias : |m - g| ≤ K * a := by
    by_cases hr' : 1 < r
    · obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ (vtx n y) hr'
      change μ.val (point (vtx n y)) ≤ m at hlo
      change m ≤ μ.val (point (vtx n y)) + D * Real.sqrt (r * Real.log r) at hhi
      rw [hcenter] at hlo hhi
      have hlogr : Real.log r ≤ 2 * Real.log (2 + n) := calc
        _ ≤ Real.log ((2 + (n : ℝ)) ^ 2) :=
          Real.log_le_log (zero_lt_one.trans hr') (by nlinarith only [hr, hn', sq_nonneg (n : ℝ)])
        _ = _ := by rw [Real.log_pow]; norm_num
      have hrad : Real.sqrt (r * Real.log r) ≤ 3 * a := by
        apply (Real.sqrt_le_left (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mpr
        change r * Real.log r ≤ (3 * Real.sqrt (n * Real.log (2 + n))) ^ 2
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hn₀ (zero_le_one.trans hlog))]
        have hprod := mul_le_mul hr hlogr (Real.log_nonneg hr'.le)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hn₀)
        nlinarith only [hprod, mul_nonneg hn₀ (zero_le_one.trans hlog)]
      have hcoef : 3 * D ≤ K := (le_add_of_nonneg_right
        (mul_nonneg hE.le (Real.log_nonneg (by norm_num)))).trans (le_max_left _ _)
      calc
        |m - g| = m - g := abs_of_nonneg (sub_nonneg.mpr hlo)
        _ ≤ D * Real.sqrt (r * Real.log r) := sub_le_iff_le_add'.2 hhi
        _ ≤ D * (3 * a) := mul_le_mul_of_nonneg_left hrad hD.le
        _ = (3 * D) * a := by ring
        _ ≤ K * a := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
    · obtain ⟨hlo, hhi⟩ := hmeanUnit P hP μ hμ 0 (vtx n y) hv
      rw [point_zero, sub_zero, hcenter] at hlo
      rw [point_zero, sub_zero, hcenter] at hhi
      change g ≤ m at hlo
      change m ≤ g + E * Real.sqrt r * Real.log (2 + r) at hhi
      have hrle : r ≤ 1 := le_of_not_gt hr'
      have hsqrt : Real.sqrt r ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrle
      calc
        |m - g| = m - g := abs_of_nonneg (sub_nonneg.mpr hlo)
        _ ≤ E * Real.sqrt r * Real.log (2 + r) := sub_le_iff_le_add'.2 hhi
        _ ≤ E * 1 * Real.log 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hE.le)
            (Real.log_le_log (by linarith only [hr₀]) (by linarith only [hrle]))
            (Real.log_nonneg (by linarith only [hr₀])) (by positivity)
        _ ≤ K := by
          rw [mul_one]
          exact (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hD.le)).trans
            (le_max_left _ _)
        _ ≤ K * a := le_mul_of_one_le_right hK.le ha
  have hfluct : A * (Real.sqrt (r * x) + x) ≤ K * (Real.sqrt (n * x) + x) := by
    have hsqrt : Real.sqrt (r * x) ≤ 2 * Real.sqrt (n * x) := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hn₀ hx₀)]
      nlinarith only [mul_le_mul_of_nonneg_right hr hx₀, mul_nonneg hn₀ hx₀]
    calc
      _ ≤ A * (2 * Real.sqrt (n * x) + x) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hsqrt x) hA.le
      _ ≤ (2 * A) * (Real.sqrt (n * x) + x) := by nlinarith only [mul_nonneg hA.le hx₀]
      _ ≤ K * (Real.sqrt (n * x) + x) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (Real.sqrt_nonneg _) hx₀)
  refine (measure_mono ?_).trans (hconc P hP 0 (vtx n y) hv x hx)
  intro ω hω
  change K * (a + Real.sqrt (n * x) + x) < |(passageTime ω 0 (vtx n y) : ℝ) - g| at hω
  simp only [Set.mem_ofPred_eq, point_zero, sub_zero]
  change A * (Real.sqrt (r * x) + x) < |(passageTime ω 0 (vtx n y) : ℝ) - m|
  linarith only [hω, hbias, hfluct, abs_sub_le (passageTime ω 0 (vtx n y) : ℝ) m g]

/-- (u:trial) admissibility and the a-priori bound (pl:850). -/
theorem upperTailParam_spec (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s →
      1 ≤ upperTailParam P μ ρ s ∧ UpperTailAt P μ ρ s (upperTailParam P μ ρ s) ∧
      upperTailParam P μ ρ s ≤
        C * (s : ℝ) ^ ((1 : ℝ) / 4 - ρ / 2) * Real.sqrt (Real.log (2 + s)) := by
  obtain ⟨K, hK, htail⟩ := upper_record_ordinary F hF P hP μ hμ
  obtain ⟨c, _, hc, _, hB⟩ := envelopeB_bounds_of_abs_le μ hρ hρ' 1
  let C := max 1 (3 * K / c)
  have hC : 1 ≤ C := le_max_left _ _
  have hcoeff : 3 * K ≤ c * C ^ 2 := by
    have h := (div_le_iff₀ hc).1 (le_max_right 1 (3 * K / c))
    have hsq : C ≤ C ^ 2 := by nlinarith only [hC, sq_nonneg (C - 1)]
    change 3 * K ≤ C * c at h
    exact h.trans ((mul_comm C c).le.trans (mul_le_mul_of_nonneg_left hsq hc.le))
  refine ⟨C, zero_lt_one.trans_le hC, fun s hs => ?_⟩
  let b := C * (s : ℝ) ^ ((1 : ℝ) / 4 - ρ / 2) * Real.sqrt (Real.log (2 + s))
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs'
  have hlog := upper_record_log_one_le hs'
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hs' (by linarith)))
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlog)
  have htrial : UpperTailAt P μ ρ s b := by
    intro y hy x hx
    let t := (y : ℝ) / s
    have ht : |t| ≤ 1 := by
      dsimp only [t]
      rw [abs_div, abs_of_pos hs₀]
      exact (div_le_one hs₀).mpr hy
    have hscale := (hB t ht (b * x) s (one_le_mul_of_one_le_of_one_le hb hx) hs').1
    have hlog₀ := zero_le_one.trans hlog
    have hx₀ := zero_le_one.trans hx
    let S := Real.sqrt s * Real.log (2 + s)
    have hroot : 1 ≤ Real.sqrt s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs'
    have hrootS : Real.sqrt s ≤ S := le_mul_of_one_le_right (Real.sqrt_nonneg _) hlog
    have hS : 1 ≤ S := hroot.trans hrootS
    have hxSq : x ≤ x ^ 2 := by nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx)]
    have hbnd : Real.sqrt (s * Real.log (2 + s)) + Real.sqrt (s * x) + x ≤ 3 * (S * x ^ 2) := by
      have h₁ : Real.sqrt (s * Real.log (2 + s)) ≤ S := by
        rw [Real.sqrt_mul hs₀.le]
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact (Real.sqrt_le_iff).mpr ⟨hlog₀, by
          simpa only [pow_two] using le_mul_of_one_le_right hlog₀ hlog⟩
      have h₂ : Real.sqrt (s * x) ≤ S * x ^ 2 := by
        rw [Real.sqrt_mul hs₀.le]
        exact mul_le_mul hrootS ((Real.sqrt_le_iff.mpr ⟨hx₀, hxSq⟩).trans hxSq)
          (Real.sqrt_nonneg _) (zero_le_one.trans hS)
      have h₃ : x ≤ S * x ^ 2 :=
        hxSq.trans (le_mul_of_one_le_left (sq_nonneg _) hS)
      linarith only [h₁.trans (le_mul_of_one_le_right (zero_le_one.trans hS) (hx.trans hxSq)), h₂,
        h₃]
    have hthreshold : K * (Real.sqrt (s * Real.log (2 + s)) + Real.sqrt (s * x) + x) ≤
        envelopeB μ ρ (b * x) s t := calc
      _ ≤ K * (3 * (S * x ^ 2)) := mul_le_mul_of_nonneg_left hbnd hK.le
      _ = (3 * K) * (S * x ^ 2) := by ring
      _ ≤ (c * C ^ 2) * (S * x ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (zero_le_one.trans hS) (sq_nonneg _))
      _ = c * (b * x) ^ 2 * (s : ℝ) ^ ρ := by
        rw [mul_assoc c (C ^ 2)]
        exact (congrArg (c * ·) (upper_record_amplitude_sq C ρ s x hs₀ hlog₀).symm).trans
          (mul_assoc c ((b * x) ^ 2) ((s : ℝ) ^ ρ)).symm
      _ ≤ _ := hscale
    exact (measure_mono fun _ hω => hthreshold.trans_lt hω).trans (htail s y x hs hy hx)
  let trials := {a : ℝ | 1 ≤ a ∧ UpperTailAt P μ ρ s a}
  have hmem : b ∈ trials := ⟨hb, htrial⟩
  have hne : trials.Nonempty := ⟨b, hmem⟩
  have hbelow : BddBelow trials := ⟨1, fun _ ha => ha.1⟩
  exact ⟨le_csInf hne fun _ ha => ha.1, upperTailAt_sInf P μ hρ hs hne, csInf_le hbelow hmem⟩

private theorem upper_record_linear_bound {c K n x Q : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hn : 1 ≤ n) (hx : 1 ≤ x) (hlo : c * x ^ 2 ≤ Q)
    (hhi : Q ≤ K * (Real.sqrt (n * Real.log (2 + n)) + Real.sqrt (n * x) + x)) :
    Q ≤ K * (3 + 2 * max 1 (5 * K / c)) * n := by
  have hn₀ := zero_le_one.trans hn
  have hx₀ := zero_le_one.trans hx
  have hbase : Real.sqrt (n * Real.log (2 + n)) ≤ 2 * n := by
    apply (Real.sqrt_le_left (mul_nonneg two_pos.le hn₀)).mpr
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 2 + n by linarith only [hn])
    nlinarith only [mul_le_mul_of_nonneg_left hlog hn₀, mul_nonneg hn₀ (sub_nonneg.mpr hn)]
  have hsqrt : Real.sqrt (n * x) ≤ n + x :=
    (Real.sqrt_le_left (add_nonneg hn₀ hx₀)).mpr
      (by nlinarith only [sq_nonneg n, sq_nonneg x, mul_nonneg hn₀ hx₀])
  have hrough : Q ≤ K * (3 * n + 2 * x) := hhi.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hbase, hsqrt]) hK.le)
  let L := max 1 (5 * K / c)
  have hxL : x ≤ L * n := by
    by_cases h : x ≤ n
    · exact h.trans (le_mul_of_one_le_left hn₀ (le_max_left _ _))
    · have hnx : n ≤ x := (lt_of_not_ge h).le
      have hQx := hrough.trans (mul_le_mul_of_nonneg_left
        (show 3 * n + 2 * x ≤ 5 * x by linarith only [hnx]) hK.le)
      have hcx : c * x ≤ 5 * K := by
        apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hx)
        nlinarith only [hlo, hQx]
      have hxc : x ≤ 5 * K / c := (le_div_iff₀ hc).mpr (by rwa [mul_comm])
      exact (hxc.trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) hn)
  calc
    Q ≤ K * (3 * n + 2 * x) := hrough
    _ ≤ K * (3 * n + 2 * (L * n)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hxL]) hK.le
    _ = K * (3 + 2 * L) * n := by ring

/-- (u:wbd), probabilistic part (pl:876–880): at a failure, `Q ≤ C(√(n log(2+n)) + √(nx) + x)`,
and the deterministic consequences `c Z² n^ρ ≤ Q`, `c Q ≤ w ≤ Q²/Z²`, `w ≤ C n`. -/
theorem upper_failure_scales (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (Z x : ℝ) (y : ℤ), 1 ≤ n → 1 ≤ Z → 1 ≤ x → x ≤ Z →
      |(y : ℝ)| ≤ n →
      ENNReal.ofReal (Real.exp (-x)) <
        P {ω | envelopeB μ ρ Z n ((y : ℝ) / n) / 4 <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} →
      envelopeB μ ρ Z n ((y : ℝ) / n) ≤
          C * (Real.sqrt (n * Real.log (2 + n)) + Real.sqrt (n * x) + x) ∧
      c * Z ^ 2 * (n : ℝ) ^ ρ ≤ envelopeB μ ρ Z n ((y : ℝ) / n) ∧
      c * envelopeB μ ρ Z n ((y : ℝ) / n) ≤
          scWidth μ n ((y : ℝ) / n) (envelopeB μ ρ Z n ((y : ℝ) / n)) ∧
      Z ^ 2 * scWidth μ n ((y : ℝ) / n) (envelopeB μ ρ Z n ((y : ℝ) / n)) ≤
          envelopeB μ ρ Z n ((y : ℝ) / n) ^ 2 ∧
      scWidth μ n ((y : ℝ) / n) (envelopeB μ ρ Z n ((y : ℝ) / n)) ≤ C * n := by
  obtain ⟨K₀, hK₀, htail⟩ := upper_record_ordinary F hF P hP μ hμ
  obtain ⟨c, hc, hbounds⟩ := scWidth_bounds μ hρ hρ'.le
  let K := 4 * K₀
  let L := K * (3 + 2 * max 1 (5 * K / c))
  let M := μ.val (pt2 0 1)
  let G := slopeCost μ 0 + M
  have hK : 0 < K := mul_pos (by norm_num) hK₀
  have hM : 0 < M := by
    refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ?_)
    intro h
    have hz := congrArg (fun p : Pt 1 => p.snd (0 : Fin 1)) (μ.property _ h)
    change (1 : ℝ) = 0 at hz
    exact one_ne_zero hz
  let C := max K ((L + 2 * G) / M)
  refine ⟨c, C, hc, hK.trans_le (le_max_left _ _), ?_⟩
  intro n Z x y hn hZ hx hxZ hy hfail
  let t := (y : ℝ) / n
  let Q := envelopeB μ ρ Z n t
  let w := scWidth μ n t Q
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have ht : |t| ≤ 1 := by
    dsimp only [t]
    rw [abs_div, abs_of_pos hn₀]
    exact (div_le_one hn₀).mpr hy
  obtain ⟨hf, hlip, hwQ, _⟩ := hbounds n Z t hn hZ (ht.trans (by norm_num))
  have hQ : 0 < Q := (mul_pos (mul_pos hc (pow_pos (zero_lt_one.trans_le hZ) 2))
    (Real.rpow_pos_of_pos hn₀ ρ)).trans_le hf
  have hupper : Q ≤ K * (Real.sqrt (n * Real.log (2 + n)) + Real.sqrt (n * x) + x) := by
    by_contra! h
    have hthreshold : K₀ * (Real.sqrt (n * Real.log (2 + n)) + Real.sqrt (n * x) + x) ≤ Q / 4 :=
      (le_div_iff₀ (by norm_num)).mpr (by
        dsimp only [K] at h
        linarith only [h])
    exact hfail.not_ge ((measure_mono fun _ hω => hthreshold.trans_lt hω).trans
      (htail n y x hn hy hx))
  have hx₀ := zero_le_one.trans hx
  have hxQ : c * x ^ 2 ≤ Q := calc
    _ ≤ c * Z ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀ hxZ 2) hc.le
    _ ≤ c * Z ^ 2 * (n : ℝ) ^ ρ :=
      le_mul_of_one_le_right (mul_nonneg hc.le (sq_nonneg _)) (Real.one_le_rpow hn' hρ.le)
    _ ≤ Q := hf
  have hlin : Q ≤ L * n := upper_record_linear_bound hc hK hn' hx hxQ hupper
  have hg : slopeCost μ t ≤ G := by
    have h := (le_abs_self (slopeCost μ t - slopeCost μ 0)).trans
      (abs_slopeCost_sub_le μ t 0)
    rw [sub_zero] at h
    have hm := mul_le_mul_of_nonneg_left ht hM.le
    dsimp only [G, M] at *
    linarith only [h, hm]
  obtain ⟨hw, heq⟩ := scWidth_spec μ hn₀ hQ t
  have hgrowth : w * M - (n : ℝ) * (2 * slopeCost μ t) ≤ Q := by
    have h := abs_mul_sub_le_secondDiff μ t (w / n)
    rw [abs_of_pos (div_pos hw hn₀)] at h
    calc
      _ = (n : ℝ) * (w / n * M - 2 * slopeCost μ t) := by field_simp
      _ ≤ (n : ℝ) * secondDiff μ t (w / n) := mul_le_mul_of_nonneg_left h hn₀.le
      _ = Q := heq
  have hwC : w ≤ (L + 2 * G) / M * n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hM).mpr
    nlinarith only [hgrowth, hlin, mul_le_mul_of_nonneg_left hg hn₀.le]
  refine ⟨hupper.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_), hf, hlip, hwQ,
    hwC.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn₀.le)⟩
  positivity

end FPPCurvature
