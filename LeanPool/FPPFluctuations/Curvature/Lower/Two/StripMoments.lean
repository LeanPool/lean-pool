/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTree.Strip
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowTree.Exception
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Curvature.Contact.Basic.Classical
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation

/-! The exceptional configurations in strip comparison contribute a bounded amount
to the expected positive strip error (pl:1675). -/

public section

namespace FPPCurvature

open MeasureTheory CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice Set
open scoped NNReal ENNReal

/-- The expected positive error in a substrip is controlled by the absolute free
error, the comparison threshold and a bounded exceptional contribution. -/
theorem two_strip_positive_error_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (K Q : ℝ) (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (m : ℕ), 2 ≤ m → ∀ b i y : ℤ,
      |(y : ℝ) - i| ≤ K * m → ∀ L G : ℝ, 0 ≤ L →
      P {ω | (passageTime ω (vtx b i) (vtx (b + m) y) : ℝ≥0∞) + ENNReal.ofReal L <
          stripTime b (b + m) ω (vtx b i) (vtx (b + m) y)} ≤
        ENNReal.ofReal (Q * (m : ℝ) ^ (-2 : ℝ)) →
      (∫ ω, max ((stripTime b (b + m) ω (vtx b i) (vtx (b + m) y)).toReal - G) 0 ∂P) ≤
        (∫ ω, |(passageTime ω (vtx b i) (vtx (b + m) y) : ℝ) - G| ∂P) + L + B := by
  obtain ⟨C, D, hC, hD, htail⟩ := powTree_strip_path_tail F hU.exp_moment P hP
  obtain ⟨J, hJ, hbound⟩ := powTree_integral_indicator_le P
  obtain ⟨α, hα, hmoment⟩ := hU.exp_moment
  have hweight := integrable_coe_of_exp hα hmoment
  let B := (C * (K + 2) + 2 * D) * Q + 2 * D * J
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro m hm b i y hy L G hL hprob
  let u := vtx b i
  let v := vtx (b + m) y
  let S := fun ω => stripTime b (b + m) ω u v
  let T := fun ω => passageTime ω u v
  let A := {ω | (T ω : ℝ≥0∞) + ENNReal.ofReal L < S ω}
  have hA : MeasurableSet A := measurableSet_lt
    (measurable_coe_nnreal_ennreal.comp (measurable_passageTime u v) |>.add_const _)
    (measurable_stripTime b (b + m) u v)
  have hS : Integrable (fun ω => (S ω).toReal) P :=
    powTree_integrable_strip F hweight P hP hm b i y
  have hT : Integrable (fun ω => (T ω : ℝ)) P :=
    IsIIDWeights.integrable_passageTime hP hweight u v
  have hmax : Integrable (fun ω => max ((S ω).toReal - G) 0) P :=
    (hS.sub (integrable_const G)).sup (integrable_const 0)
  have habs : Integrable (fun ω => |(T ω : ℝ) - G|) P :=
    (hT.sub (integrable_const G)).abs
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ : (1 : ℝ) ≤ m := by linarith only [hmR]
  have hm₀ := zero_lt_one.trans_le hm₁
  have hsqrt : 1 ≤ Real.sqrt (m : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm₁
  have hmprob : P.real A ≤ Q * (m : ℝ) ^ (-2 : ℝ) := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ Q * (m : ℝ) ^ (-2 : ℝ))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
  have hind := hbound hS hD hsqrt
    (show 0 ≤ C * ((m : ℝ) + |(y : ℝ) - i| + 2) by positivity)
    (htail m hm b i y) hA
  rw [Real.sq_sqrt hm₀.le] at hind
  have hcoeff : C * ((m : ℝ) + |(y : ℝ) - i| + 2) + 2 * D * m ≤
      (C * (K + 2) + 2 * D) * m := by
    have hh := mul_le_mul_of_nonneg_left
      (show (m : ℝ) + |(y : ℝ) - i| + 2 ≤ (K + 2) * m by
        linarith only [hy, hmR]) hC.le
    linarith only [hh]
  have hrpow : (m : ℝ) * (m : ℝ) ^ (-2 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hm₀.le, Real.rpow_ofNat, ← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith only [hm₁, mul_nonneg hm₀.le (sub_nonneg.mpr hm₁)]
  have hind' : (∫ ω, A.indicator (fun ω => (S ω).toReal) ω ∂P) ≤ B := by
    refine hind.trans (add_le_add ?_ ?_)
    · calc
        _ ≤ ((C * (K + 2) + 2 * D) * m) * (Q * (m : ℝ) ^ (-2 : ℝ)) :=
          mul_le_mul hcoeff hmprob ENNReal.toReal_nonneg (by positivity)
        _ = ((C * (K + 2) + 2 * D) * Q) * ((m : ℝ) * (m : ℝ) ^ (-2 : ℝ)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hrpow
    · have he : Real.exp (-Real.sqrt (m : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
      calc
        _ ≤ (2 * D * 1) * J := by gcongr
        _ = _ := by ring
  have hLInt : Integrable (fun ω => |(T ω : ℝ) - G| + L) P :=
    habs.add (integrable_const L)
  calc
    _ ≤ ∫ ω, |(T ω : ℝ) - G| + L + A.indicator (fun ω => (S ω).toReal) ω ∂P := by
      apply integral_mono hmax ((habs.add (integrable_const L)).add (hS.indicator hA))
      intro ω
      have hnon : 0 ≤ |(T ω : ℝ) - G| + L := add_nonneg (abs_nonneg _) hL
      simp only [Pi.add_apply]
      by_cases hw : ω ∈ A
      · rw [indicator_of_mem hw]
        have hTG : -G ≤ |(T ω : ℝ) - G| :=
          (by linarith only [NNReal.coe_nonneg (T ω)] : -G ≤ (T ω : ℝ) - G).trans (le_abs_self _)
        exact max_le (by linarith only [hTG, hL]) (add_nonneg hnon ENNReal.toReal_nonneg)
      · rw [indicator_of_notMem hw, add_zero]
        have hgood : S ω ≤ (T ω : ℝ≥0∞) + ENNReal.ofReal L := le_of_not_gt hw
        have hreal := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hgood
        rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
          ENNReal.toReal_ofReal hL] at hreal
        exact max_le (by linarith only [hreal, le_abs_self ((T ω : ℝ) - G)]) hnon
    _ = (∫ ω, |(T ω : ℝ) - G| ∂P) + L +
        ∫ ω, A.indicator (fun ω => (S ω).toReal) ω ∂P := by
      rw [integral_add hLInt (hS.indicator hA),
        integral_add habs (integrable_const L), integral_const]
      simp
    _ ≤ _ := add_le_add_right hind' _

/-- Translation invariance transfers the free error estimate to a chord starting
at any lattice vertex. -/
theorem two_integral_abs_free_translate (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (m : ℕ) (b i y : ℤ) (G : ℝ) :
    (∫ ω, |(passageTime ω (vtx b i) (vtx (b + m) y) : ℝ) - G| ∂P) =
      ∫ ω, |(passageTime ω 0 (vtx m (y - i)) : ℝ) - G| ∂P := by
  have h := identDistrib_passageTime_add (IsIIDWeights.measurePreserving_translate hP (vtx b i))
    0 (vtx m (y - i))
  have hv : vtx (m : ℤ) (y - i) + vtx b i = vtx (b + m) y := by
    apply Prod.ext
    · exact add_comm (m : ℤ) b
    · funext j
      exact sub_add_cancel y i
  rw [zero_add, hv] at h
  exact (h.comp (continuous_abs.measurable.comp (measurable_coe_nnreal_real.sub_const
  G))).integral_eq

/-- Concatenation bounds the absolute tangent error by twice the sum of the
expected positive chord errors and the deterministic tangent excess. -/
theorem two_integral_abs_of_chords (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (m l n : ℕ) (hm : 2 ≤ m) (hl : 2 ≤ l) (hml : m + l = n) (i j a : ℤ)
    (t G₁ G₂ E : ℝ) (hd : DifferentiableAt ℝ (slopeCost μ) t) (hE : 0 ≤ E)
    (hG : G₁ + G₂ - (n * slopeCost μ t + deriv (slopeCost μ) t * ((a : ℝ) - i - n * t)) ≤ E) :
    let X := fun ω : Config 1 => (stripTime 0 n ω (vtx 0 i) (vtx n a)).toReal -
      (n * slopeCost μ t + deriv (slopeCost μ) t * ((a : ℝ) - i - n * t))
    Integrable X P ∧ (∫ ω, |X ω| ∂P) ≤
      2 * ((∫ ω, max ((stripTime 0 m ω (vtx 0 i) (vtx m j)).toReal - G₁) 0 ∂P) +
        (∫ ω, max ((stripTime m n ω (vtx m j) (vtx n a)).toReal - G₂) 0 ∂P) + E) := by
  obtain ⟨α, hα, hmoment⟩ := hU.exp_moment
  have hweight := integrable_coe_of_exp hα hmoment
  have hn : 2 ≤ n := by omega
  have hadd : (m : ℤ) + (l : ℤ) = n := by exact_mod_cast hml
  let S := fun ω => stripTime 0 n ω (vtx 0 i) (vtx n a)
  let S₁ := fun ω => stripTime 0 m ω (vtx 0 i) (vtx m j)
  let S₂ := fun ω => stripTime m n ω (vtx m j) (vtx n a)
  let price := n * slopeCost μ t + deriv (slopeCost μ) t * ((a : ℝ) - i - n * t)
  intro X
  have hS : Integrable (fun ω => (S ω).toReal) P := by
    simpa only [zero_add] using powTree_integrable_strip F hweight P hP hn 0 i a
  have hS₁ : Integrable (fun ω => (S₁ ω).toReal) P := by
    simpa only [zero_add] using powTree_integrable_strip F hweight P hP hm 0 i j
  have hS₂ : Integrable (fun ω => (S₂ ω).toReal) P := by
    simpa only [hadd] using powTree_integrable_strip F hweight P hP hl (m : ℤ) j a
  have hX : Integrable X P := hS.sub (integrable_const price)
  have hpos : 0 ≤ ∫ ω, X ω ∂P := by
    have hT := IsIIDWeights.integrable_passageTime hP hweight (vtx 0 i) (vtx n a)
    have hTS := integral_mono hT hS (fun ω => by
      have hfin := powTree_strip_finite hn 0 i a ω
      rw [zero_add] at hfin
      simpa only [ENNReal.coe_toReal] using
        ENNReal.toReal_mono hfin (passageTime_le_stripTime 0 n ω (vtx 0 i) (vtx n a)))
    have hne : vtx 0 i ≠ vtx n a := fun h => by
      have he : (0 : ℤ) = n := congrArg Prod.fst h
      omega
    obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds_of_useful F hU
    have hμT := (hmean P hP μ hμ _ _ hne).1
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [powTree_point_vtx_sub, Int.cast_natCast, Int.cast_zero, sub_zero,
      powTree_norm_pt2_of_pos μ hn₀] at hμT
    have hs := mul_le_mul_of_nonneg_left (powTree_slope_support μ hd (((a : ℝ) - i) / n)) hn₀.le
    have he : (n : ℝ) * (((a : ℝ) - i) / n - t) = (a : ℝ) - i - n * t := by field_simp
    rw [mul_add, mul_left_comm (n : ℝ) (deriv (slopeCost μ) t), he] at hs
    change 0 ≤ ∫ ω, (S ω).toReal - price ∂P
    rw [integral_sub hS (integrable_const price), integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    exact sub_nonneg.mpr (hs.trans (hμT.trans hTS))
  let Y₁ := fun ω => max ((S₁ ω).toReal - G₁) 0
  let Y₂ := fun ω => max ((S₂ ω).toReal - G₂) 0
  have hY₁ : Integrable Y₁ P := (hS₁.sub (integrable_const G₁)).sup (integrable_const 0)
  have hY₂ : Integrable Y₂ P := (hS₂.sub (integrable_const G₂)).sup (integrable_const 0)
  let Y := fun ω => Y₁ ω + Y₂ ω + E
  have hY : Integrable Y P := (hY₁.add hY₂).add (integrable_const E)
  have hXY (ω : Config 1) : |X ω| ≤ 2 * Y ω - X ω := by
    have hS₁fin := powTree_strip_finite hm 0 i j ω
    rw [zero_add] at hS₁fin
    have hS₂fin := powTree_strip_finite hl (m : ℤ) j a ω
    rw [hadd] at hS₂fin
    have h₁ := stripTime_anti (le_refl (0 : ℤ))
      (show (m : ℤ) ≤ n by omega) ω (vtx 0 i) (vtx m j)
    have h₂ := stripTime_anti (show (0 : ℤ) ≤ m by omega)
      (le_refl (n : ℤ)) ω (vtx m j) (vtx n a)
    have hcat := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS₁fin, hS₂fin⟩)
      ((stripTime_triangle 0 n ω (vtx 0 i) (vtx m j) (vtx n a)).trans (add_le_add h₁ h₂))
    rw [ENNReal.toReal_add hS₁fin hS₂fin] at hcat
    have hXle : X ω ≤ Y ω := by
      change (S ω).toReal - price ≤ Y₁ ω + Y₂ ω + E
      linarith only [hcat, hG, le_max_left ((S₁ ω).toReal - G₁) 0,
        le_max_left ((S₂ ω).toReal - G₂) 0]
    have hYnon : 0 ≤ Y ω := add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) hE
    rw [abs_le]
    constructor <;> linarith only [hXle, hYnon]
  refine ⟨hX, ?_⟩
  have hi := integral_mono hX.abs ((hY.const_mul 2).sub hX) hXY
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (hY.const_mul 2) hX, integral_const_mul] at hi
  have hYeq : (∫ ω, Y ω ∂P) = (∫ ω, Y₁ ω ∂P) + (∫ ω, Y₂ ω ∂P) + E := by
    have hh : Integrable (fun ω => Y₁ ω + Y₂ ω) P := hY₁.add hY₂
    dsimp only [Y]
    rw [integral_add hh (integrable_const E), integral_add hY₁ hY₂, integral_const]
    simp
  rw [hYeq] at hi
  exact hi.trans (sub_le_self _ hpos)

end FPPCurvature
