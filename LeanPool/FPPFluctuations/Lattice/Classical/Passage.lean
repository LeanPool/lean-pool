/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Statements
import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Inputs.IntegralPassageTimeLeTimeConstantAdd

/-! # Classical concentration and mean bounds for planar passage times -/

public section

open MeasureTheory CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

namespace FPPLattice

private theorem one_le_norm_lattice_point {z : Vertex 1} (hz : z ≠ 0) : 1 ≤ ‖point z‖ := by
  have hs : ‖point z‖ ^ 2 = (z.1 : ℝ) ^ 2 + (z.2 0 : ℝ) ^ 2 := by
    rw [norm_point_sq, PiLp.norm_sq_eq_of_L2]
    simp [transversePoint, Real.norm_eq_abs, sq_abs]
  have hi : 0 < z.1 ^ 2 + z.2 0 ^ 2 := by
    by_contra! h
    apply hz
    have h₁ : z.1 = 0 := by nlinarith [sq_nonneg (z.2 0)]
    have h₂ : z.2 0 = 0 := by nlinarith [sq_nonneg z.1]
    exact Prod.ext h₁ (funext fun j => by simpa [Subsingleton.elim j 0] using h₂)
  have hi' : (1 : ℝ) ≤ (z.1 : ℝ) ^ 2 + (z.2 0 : ℝ) ^ 2 := by
    exact_mod_cast (show (1 : ℤ) ≤ z.1 ^ 2 + z.2 0 ^ 2 by omega)
  nlinarith only [hs, hi', norm_nonneg (point z)]

/-- With an exponential moment every passage time is integrable. -/
theorem integrable_passageTime_of_exp (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (x y : Vertex 1) : Integrable (fun ω => (passageTime ω x y : ℝ)) P := by
  obtain ⟨b, hb, h⟩ := hexp
  exact IsIIDWeights.integrable_passageTime hP (integrable_coe_of_exp hb h) x y

private theorem lattice_deviation_scale {r n v C : ℝ} (hr : 1 ≤ r) (hn : 0 ≤ n)
    (hnr : 1 + n ≤ 3 * r) (hv : 1 ≤ v) (hC : 3 ≤ C) :
    let z := C * (Real.sqrt (r * v) + v)
    C * v ≤ z ∧ C * v ≤ z ^ 2 / (1 + n) := by
  intro z
  have hr0 : 0 ≤ r := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hzv : C * v ≤ z := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hC0
  have hzs : C * Real.sqrt (r * v) ≤ z := by
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv0) hC0
  have hsq : (C * Real.sqrt (r * v)) ^ 2 ≤ z ^ 2 :=
    pow_le_pow_left₀ (by positivity) hzs 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hr0 hv0)] at hsq
  refine ⟨hzv, (le_div_iff₀ (by linarith)).2 ?_⟩
  calc C * v * (1 + n) ≤ C * v * (3 * r) := by gcongr
    _ = 3 * C * (r * v) := by ring
    _ ≤ C ^ 2 * (r * v) := by
      exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hC0])
        (mul_nonneg hr0 hv0)
    _ ≤ z ^ 2 := hsq

private theorem lattice_abs_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) (z v : ℝ)
    (h₁ : P {ω | f ω ≤ -z} ≤ ENNReal.ofReal (Real.exp (-v) / 2))
    (h₂ : P {ω | z ≤ f ω} ≤ ENNReal.ofReal (Real.exp (-v) / 2)) :
    P {ω | z < |f ω|} ≤ ENNReal.ofReal (Real.exp (-v)) := by
  have hsub : {ω | z < |f ω|} ⊆ {ω | f ω ≤ -z} ∪ {ω | z ≤ f ω} := by
    intro ω hω
    change z < |f ω| at hω
    rcases le_or_gt 0 (f ω) with hf | hf
    · rw [abs_of_nonneg hf] at hω
      exact Or.inr hω.le
    · rw [abs_of_neg hf] at hω
      exact Or.inl (lt_neg.mp hω).le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private theorem lattice_tail_prefactor {K k C v q : ℝ} (hK : 1 ≤ K) (hk : 0 < k)
    (hC : (1 + Real.log (2 * K)) / k ≤ C)
    (hv : 1 ≤ v) (hq : C * v ≤ q) :
    K * Real.exp (-(k * q)) ≤ Real.exp (-v) / 2 := by
  have hK0 : 0 < 2 * K := by linarith
  have hlog : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  have hkC : 1 + Real.log (2 * K) ≤ k * C := by
    simpa only [mul_comm C k] using (div_le_iff₀ hk).mp hC
  have hq' := mul_le_mul_of_nonneg_left hq hk.le
  have hv' := mul_le_mul_of_nonneg_left hv hlog
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc K * Real.exp (-(k * q)) * 2 =
        Real.exp (Real.log (2 * K) + -(k * q)) := by
          rw [Real.exp_add, Real.exp_log hK0]
          ring
    _ ≤ Real.exp (-v) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hq', hv', mul_le_mul_of_nonneg_right hkC (by linarith : 0 ≤ v)]

/-- **Concentration in both ranges** (corridors.tex eq. `ordinary`, second line; lattice.tex
eq. `basic`; uniform in the pair, hence in the direction). -/
theorem measure_abs_passageTime_sub_integral_gt_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ x y : Vertex 1, x ≠ y → ∀ v : ℝ, 1 ≤ v →
        P {ω | C * (Real.sqrt (‖point y - point x‖ * v) + v) <
            |(passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  obtain ⟨α, a, c, hconc⟩ := exists_concHyp_of_kestenEstimate hW (kestenEstimate le_rfl F hW.2)
  let K := tailConst F α a c
  let k := tailRate F α a c
  let C := max 3 ((1 + Real.log (2 * K)) / k)
  have h₀ := hconc _ (isIIDWeights_infinitePi F)
  have hK : 1 ≤ K := h₀.one_le_tailConst
  have hk : 0 < k := h₀.tailRate_pos
  have hC : 3 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, fun P _ hP x y hxy v hv => ?_⟩
  have h := hconc P hP
  let r := ‖point y - point x‖
  let n : ℝ := l1Dist x y
  let z := C * (Real.sqrt (r * v) + v)
  have hr : 1 ≤ r := by
    simpa only [r, point_sub] using one_le_norm_lattice_point (sub_ne_zero.mpr hxy.symm)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hn' : n ≤ 2 * r := by
    have heq : l1Dist x y = l1Dist 0 (y - x) := by
      simp [l1Dist, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    change (l1Dist x y : ℝ) ≤ 2 * ‖point y - point x‖
    rw [heq, ← point_sub]
    have h := l1Dist_zero_le_norm_point (y - x)
    norm_num at h
    simpa only [point_sub] using h
  obtain ⟨hzv, hzq⟩ := lattice_deviation_scale hr hn (by linarith) hv hC
  have hz : 0 ≤ z := (mul_nonneg (by linarith) (by linarith)).trans hzv
  have hmin : C * v ≤ min (z ^ 2 / (1 + n)) z := le_min hzq hzv
  have htail {A b q : ℝ} (hA : A ≤ K) (hb : k ≤ b) (hq : C * v ≤ q) :
      A * Real.exp (-(b * q)) ≤ Real.exp (-v) / 2 := by
    have hq0 : 0 ≤ q := (mul_nonneg (by linarith) (by linarith)).trans hq
    refine (mul_le_mul hA (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)).trans
      (lattice_tail_prefactor hK hk (le_max_right _ _) hv hq)
    exact neg_le_neg (mul_le_mul_of_nonneg_right hb hq0)
  apply lattice_abs_tail P _ z v
  · exact (h.measure_passageTime_sub_le_neg_le x y hz).trans (ENNReal.ofReal_le_ofReal
      (htail (le_max_left _ _) (min_le_left _ _) hzq))
  · exact (h.measure_le_passageTime_sub_le x y hz).trans (ENNReal.ofReal_le_ofReal
      (htail (le_max_right _ _) (min_le_right _ _) hmin))

/-- **The nonrandom error** (corridors.tex eq. `ordinary`, first line):
`0 ≤ ET(x,y) − μ(y−x) ≤ C √r log(2+r)`, `r = |y − x|`. -/
theorem integral_passageTime_sub_timeConstant_bounds (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hW : AssumptionW 1 F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ x y : Vertex 1, x ≠ y →
        μ.val (point y - point x) ≤ ∫ ω, (passageTime ω x y : ℝ) ∂P ∧
          ∫ ω, (passageTime ω x y : ℝ) ∂P ≤ μ.val (point y - point x) +
            C * Real.sqrt ‖point y - point x‖ * Real.log (2 + ‖point y - point x‖) := by
  obtain ⟨C₀, hC₀, hmean⟩ := CurvatureVariance.integral_passageTime_le_timeConstant_add le_rfl F hW
  obtain ⟨b, hb, hmoment⟩ := hW.1
  let C := max C₀ (2 * weightMean F)
  refine ⟨C, hC₀.trans_le (le_max_left _ _), fun P _ hP μ hμ x y hxy => ?_⟩
  have hT := IsIIDWeights.measurePreserving_translate hP
  have hI := integrable_passageTime_of_exp F hW.1 P hP
  rw [integral_passageTime_eq_meanTime hT, ← point_sub]
  let z := y - x
  let r := ‖point z‖
  have hr : 1 ≤ r := one_le_norm_lattice_point (sub_ne_zero.mpr hxy.symm)
  have hlog : 1 ≤ Real.log (2 + r) := by
    have h : 0 ≤ r + 1 := by linarith
    have hratio : 1 ≤ 2 * (r + 1) / (r + 1 + 2) := (le_div_iff₀ (by linarith)).2 (by linarith)
    simpa only [show 1 + (r + 1) = 2 + r by ring] using
      hratio.trans (Real.le_log_one_add_of_nonneg h)
  refine ⟨le_meanTime hT hI hμ z, ?_⟩
  change meanTime P z ≤ μ.val (point z) + C * Real.sqrt r * Real.log (2 + r)
  by_cases hr' : 1 < r
  · have hlogr : Real.log r ≤ Real.log (2 + r) := Real.log_le_log (by linarith) (by linarith)
    have hs : Real.sqrt (Real.log r) ≤ Real.log (2 + r) := by
      have h := Real.sq_sqrt (Real.log_nonneg hr)
      nlinarith only [h, hlogr, hlog, Real.sqrt_nonneg (Real.log r),
        sq_nonneg (Real.sqrt (Real.log r) - 1), mul_nonneg (sub_nonneg.mpr hlog) (by linarith :
          0 ≤ Real.log (2 + r))]
    refine (hmean P hP μ hμ z hr').2.trans ?_
    change μ.val (point z) + C₀ * Real.sqrt (r * Real.log r) ≤ _
    rw [Real.sqrt_mul (by linarith : 0 ≤ r), ← mul_assoc]
    gcongr
    exact le_max_left _ _
  · have hr₁ : r = 1 := le_antisymm (le_of_not_gt hr') hr
    have hn : (l1Dist 0 z : ℝ) ≤ 2 := by
      have h := l1Dist_zero_le_norm_point z
      rw [← show r = ‖point z‖ from rfl, hr₁] at h
      norm_num at h
      exact_mod_cast h
    have hm := IsIIDWeights.integral_passageTime_le hP (integrable_coe_of_exp hb hmoment) 0 z
    change meanTime P z ≤ (l1Dist 0 z : ℝ) * weightMean F at hm
    have hC : 0 ≤ C := hC₀.le.trans (le_max_left _ _)
    have hμ₀ : 0 ≤ μ.val (point z) := apply_nonneg _ _
    calc meanTime P z ≤ (l1Dist 0 z : ℝ) * weightMean F := hm
      _ ≤ 2 * weightMean F := mul_le_mul_of_nonneg_right hn (weightMean_nonneg F)
      _ ≤ C := le_max_right _ _
      _ ≤ _ := by
        rw [hr₁, Real.sqrt_one, mul_one]
        rw [hr₁] at hlog
        linarith only [hμ₀, mul_le_mul_of_nonneg_left hlog hC]

end FPPLattice
