/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Caps
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Contact.Basic.Classical
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Budget
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.WindowIndex
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Individual site tests for the strip error, steep pairs, and bounded time scales. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Admissible endpoint pairs in the eight-scale time window. -/
def profileCostWindow (s a : ℝ) (x y : Vertex 1) : Prop :=
  a ≤ x.1 ∧ (y.1 : ℝ) ≤ a + 8 * s ∧ s ≤ ((y - x).1 : ℝ) ∧ ((y - x).1 : ℝ) ≤ 4 * s

private theorem profileCost_norm_le_of_close {t l r : ℝ} (x y : Vertex 1)
    (hl : l = ((y - x).1 : ℝ)) (hr : r = lineOffset t 0 (y - x)) (hpos : 0 ≤ l)
    (ht : |t| ≤ 5 / 4) (hnear : |r| ≤ l) :
    ‖point y - point x‖ ≤ 4 * l := by
  have H := reg_vtx_norm_sub_le x.1 y.1 (x.2 0) (y.2 0)
  rw [scCell_vtx_self, scCell_vtx_self] at H
  have hL : (y.1 : ℝ) - x.1 = l := by rw [hl, Prod.fst_sub, Int.cast_sub]
  rw [hL, abs_of_nonneg hpos] at H
  have hY := abs_add_le r (t * l)
  have he : r + t * l = (y.2 0 : ℝ) - x.2 0 := by
    rw [hr]
    simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, ← hL]
    ring
  rw [he, abs_mul, abs_of_nonneg hpos] at hY
  have ht' := mul_le_mul_of_nonneg_right ht hpos
  linarith only [H, hY, ht', hnear, hpos]

/-- At bounded scale, the mean correction and the concentration threshold are linear in the test
parameter.
-/
private theorem profileCost_bounded_concentration {D v S A B : ℝ} (hD : 0 ≤ D)
    (hDS : D ≤ 16 * S) (hS : 0 < S) (hv : 1 ≤ v) (hA : 0 < A) (hB : 0 < B) :
    A * (Real.sqrt (D * v) + v) + B * Real.sqrt D * Real.log (2 + D) ≤
      (A * (Real.sqrt (16 * S) + 1) + B * Real.sqrt (16 * S) * Real.log (2 + 16 * S)) * v := by
  have h₁ := Real.sqrt_le_sqrt hDS
  have h₂ : Real.sqrt (D * v) ≤ Real.sqrt (16 * S) * v := by
    rw [Real.sqrt_mul hD]
    have hv₀ := zero_le_one.trans hv
    have hh : Real.sqrt v ≤ v := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨hv₀, le_self_pow₀ hv (by decide : 2 ≠ 0)⟩
    exact mul_le_mul h₁ hh (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₃ := Real.log_le_log (show 0 < 2 + D by linarith only [hD]) (add_le_add_right hDS _)
  have h₄ : B * Real.sqrt D * Real.log (2 + D) ≤ B * Real.sqrt (16 * S) * Real.log (2 + 16 * S) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₁ hB.le) h₃
      (Real.log_nonneg (by linarith only [hD])) (by positivity)
  have hnon : 0 ≤ B * Real.sqrt (16 * S) * Real.log (2 + 16 * S) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hS]))
  have h₅ := h₄.trans (le_mul_of_one_le_right hnon hv)
  have h₆ := mul_le_mul_of_nonneg_left (add_le_add_left h₂ v) hA.le
  linarith only [h₅, h₆]

/-- The non-mesh tests, after summing over individual lattice vertices. -/
theorem profileCost_measure_raw (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    {u S c D k ε cS CS θS : ℝ}
    (hu' : u ≤ 1) (hS : 0 < S) (hc : 0 < c) (hD : 1 ≤ D)
    (hk : 0 < k) (hε : 0 < ε) (hcS : 0 < cS) (hCS : 0 < CS) (hθS : 0 < θS)
    (hK : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ x y : Vertex 1,
      0 < ((y - x).1 : ℝ) → u * ((y - x).1 : ℝ) ≤ |lineOffset t 0 (y - x)| →
      k * ‖point y - point x‖ ≤ profileK μ t ((y - x).1 : ℝ) (lineOffset t 0 (y - x)))
    (hstrip : ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
      |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 3 * ((y.1 - x.1 : ℤ) : ℝ) → ∀ v : ℝ, 1 ≤ v →
      P {ω | v < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
        ENNReal.ofReal (CS * Real.exp (-(cS * v ^ θS)))) :
    ∃ B C p : ℝ, 0 < B ∧ 0 < C ∧ 1 ≤ p ∧ ∀ {s z a h t : ℝ}, 2 ≤ s →
      1 ≤ z → |t| ≤ 5 / 4 → c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t → scaleW μ s t ≤ D * s →
      P {ω | ∃ x y : Vertex 1, profileCostWindow s a x y ∧
        let l := ((y - x).1 : ℝ)
        let r := lineOffset t 0 (y - x)
        let K := profileK μ t l r
        let err := C * (z + Real.log (profileH μ t h s x y)) ^ p * scaleR μ s t
        (u * l ≤ |r| ∧ profileCostFree μ t ω x y < (1 - ε) * K - err) ∨
        (|r| ≤ u * l ∧
          (err < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ) ∨
            (s ≤ S ∧ err < |profileCostFree μ t ω x y - K|)))} ≤
        ENNReal.ofReal (B * Real.exp (-z)) := by
  obtain ⟨T, hT, htail⟩ := measure_abs_passageTime_sub_integral_gt_le_of_useful F hU
  obtain ⟨M, hM, hmean⟩ := integral_passageTime_sub_timeConstant_bounds_of_useful F hU
  obtain ⟨J, hJ, hcount⟩ := profileCost_measure_union_pairs P
  obtain ⟨L, hL, hlog⟩ := profileCost_site_log_bound μ hD
  obtain ⟨A, p, hA, hp, hpar⟩ := profileCost_stretched_parameter hcS hθS
  obtain ⟨E₁, hE₁, he₁⟩ := profileCost_raw_budget hL hc (p := 1) one_pos
  obtain ⟨E₂, hE₂, he₂⟩ := profileCost_raw_budget hL hc hp
  let d := ε * k
  have hd : 0 < d := mul_pos hε hk
  let B₁ := T + T ^ 2 / (4 * d)
  let B₂ := T * (Real.sqrt (16 * S) + 1) + M * Real.sqrt (16 * S) * Real.log (2 + 16 * S)
  have hB₁ : 0 < B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 < B₂ := by
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith only [hS])))
  let C := (B₁ + B₂) * E₁ + A * E₂
  let p' := max 1 p
  refine ⟨J * (1 + CS), C, p', by positivity, by dsimp [C]; positivity, le_max_left _ _, ?_⟩
  intro s z a h t hs hz ht hq hwidth
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 2).trans hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hQ : 0 < scaleR μ s t := (mul_pos hc (Real.rpow_pos_of_pos hs₀ _)).trans_le hq
  let V (i j : ℤ × ℤ) := z + profileCostLogWeight i + profileCostLogWeight j
  have hV (i j : ℤ × ℤ) : 1 ≤ V i j := by
    dsimp [V]
    linarith only [hz, profileCostLogWeight_nonneg i, profileCostLogWeight_nonneg j]
  let X := profileCostSite ⌊a⌋ h t
  let Mean (x y : Vertex 1) := ∫ ω, (passageTime ω x y : ℝ) ∂P
  let Tst (x y : Vertex 1) (v : ℝ) :=
    if x ≠ y then {ω | T * (Real.sqrt (‖point y - point x‖ * v) + v) <
      |(passageTime ω x y : ℝ) - Mean x y|} else ∅
  let Strip (x y : Vertex 1) (v : ℝ) :=
    if x.1 + 2 ≤ y.1 ∧ |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 3 * ((y.1 - x.1 : ℤ) : ℝ) then
      {ω | A * v ^ p < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} else ∅
  have hTst (x y : Vertex 1) (v : ℝ) (hv : 1 ≤ v) :
      P (Tst x y v) ≤ ENNReal.ofReal (Real.exp (-v)) := by
    unfold Tst
    split
    · rename_i hxy
      exact htail P hP x y hxy v hv
    · simp only [measure_empty, zero_le]
  have hStrip (x y : Vertex 1) (v : ℝ) (hv : 1 ≤ v) :
      P (Strip x y v) ≤ ENNReal.ofReal (CS * Real.exp (-v)) := by
    unfold Strip
    split
    · rename_i hxy
      have hh := hpar v hv
      apply (hstrip x y hxy.1 hxy.2 _ hh.1).trans
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        hh.2)) hCS.le)
    · simp only [measure_empty, zero_le]
  let E (i j : ℤ × ℤ) := Tst (X i) (X j) (V i j) ∪ Strip (X i) (X j) (V i j)
  have hE (i j : ℤ × ℤ) :
      P (E i j) ≤ ENNReal.ofReal
        ((1 + CS) * Real.exp (-(z + profileCostLogWeight i + profileCostLogWeight j))) := by
    refine (measure_union_le _ _).trans (add_le_add (hTst _ _ _ (hV i j)) (hStrip _ _ _ (hV i j)))
      |>.trans_eq ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
    dsimp [V]
    congr 1
    ring
  refine (measure_mono (t := ⋃ i, ⋃ j, E i j) ?_).trans (hcount E _ z (by positivity) hE)
  rintro ω ⟨x, y, ⟨hx, hy, hl, hl'⟩, hbad⟩
  let l := ((y - x).1 : ℝ)
  let r := lineOffset t 0 (y - x)
  let K := profileK μ t l r
  let H := profileH μ t h s x y
  let Q := z + Real.log H
  let v := V (profileCostSiteIndex ⌊a⌋ h t x) (profileCostSiteIndex ⌊a⌋ h t y)
  have hv := hV (profileCostSiteIndex ⌊a⌋ h t x) (profileCostSiteIndex ⌊a⌋ h t y)
  have hv₀ := zero_le_one.trans hv
  have hl₀ : 0 < l := hs₀.trans_le hl
  have hxyR : (x.1 : ℝ) ≤ y.1 := by
    have he : l = (y.1 : ℝ) - x.1 := by simp only [l, Prod.fst_sub, Int.cast_sub]
    linarith only [hl₀, he]
  have hlZ : 0 < (y - x).1 := by exact_mod_cast (show 0 < ((y - x).1 : ℝ) from hl₀)
  have hxy : x ≠ y := by rintro rfl; simp only [sub_self, Prod.fst_zero, lt_self_iff_false] at hlZ
  have hH := profileCost_one_le_H μ hs₀ t h x y
  have hQ₁ : 1 ≤ Q := hz.trans (le_add_of_nonneg_right (Real.log_nonneg hH))
  have hvle := hlog (h := h) hs₁ hz hwidth x y hx hxyR hy
  have hv₁ := he₁ hs₁ hz hH hv₀ hq hvle
  rw [Real.rpow_one, Real.rpow_one] at hv₁
  have hv₂ := he₂ hs₁ hz hH hv₀ hq hvle
  have hbound₁ : (B₁ + B₂) * v ≤ C * Q ^ p' * scaleR μ s t := by
    have hpow : Q ≤ Q ^ p' := by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hQ₁ (le_max_left 1 p))
    have h₁ := mul_le_mul_of_nonneg_right hpow hQ.le
    have h₂ := mul_le_mul_of_nonneg_left hv₁ (show 0 ≤ B₁ + B₂ by positivity)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (B₁ + B₂) * E₁ by positivity)
    have h₄ := mul_nonneg (show 0 ≤ A * E₂ by positivity) (show 0 ≤ Q ^ p' * scaleR μ s t by
      positivity)
    dsimp only [C]
    nlinarith only [h₂, h₃, h₄]
  have hbound₂ : A * v ^ p ≤ C * Q ^ p' * scaleR μ s t := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ₁ (le_max_right 1 p))
      hQ.le
    have h₂ := mul_le_mul_of_nonneg_left hv₂ hA.le
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ A * E₂ by positivity)
    have h₄ := mul_nonneg (show 0 ≤ (B₁ + B₂) * E₁ by positivity)
      (show 0 ≤ Q ^ p' * scaleR μ s t by positivity)
    dsimp only [C]
    nlinarith only [h₂, h₃, h₄]
  refine mem_iUnion.mpr ⟨profileCostSiteIndex ⌊a⌋ h t x,
    mem_iUnion.mpr ⟨profileCostSiteIndex ⌊a⌋ h t y, ?_⟩⟩
  change ω ∈ Tst (X _) (X _) v ∪ Strip (X _) (X _) v
  simp only [X, profileCost_site_index]
  by_contra hb
  have hgood : |(passageTime ω x y : ℝ) - Mean x y| ≤
      T * (Real.sqrt (‖point y - point x‖ * v) + v) := by
    by_contra! hfail
    apply hb
    left
    simp only [Tst, ite_eq_left hxy, mem_ofPred_eq]
    exact hfail
  have hnorm := profileCost_K_eq_norm_sub μ t x y hlZ
  change K = μ.val (point y - point x) - tangentLine μ t _ (y - x) at hnorm
  obtain ⟨hmlo, hmhi⟩ := hmean P hP μ hμ x y hxy
  change μ.val (point y - point x) ≤ Mean x y at hmlo
  change Mean x y ≤ _ at hmhi
  have herr₁ : B₁ * v ≤ C * Q ^ p' * scaleR μ s t :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB₂.le) hv₀).trans hbound₁
  have herr₂ : B₂ * v ≤ C * Q ^ p' * scaleR μ s t :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₁.le) hv₀).trans hbound₁
  change (u * l ≤ |r| ∧ profileCostFree μ t ω x y < (1 - ε) * K - C * Q ^ p' * scaleR μ s t) ∨
    (|r| ≤ u * l ∧
      (C * Q ^ p' * scaleR μ s t < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ) ∨
      (s ≤ S ∧ C * Q ^ p' * scaleR μ s t < |profileCostFree μ t ω x y - K|))) at hbad
  rcases hbad with ⟨hfar, hfail⟩ | ⟨hnear, hstrip' | ⟨hsmall, hfail⟩⟩
  · have hh := hK t ht x y hl₀ hfar
    change k * ‖point y - point x‖ ≤ K at hh
    have hco := profileCost_concentration_budget (A := T) hd (norm_nonneg (point y - point x)) hv₀
    change _ ≤ d * ‖point y - point x‖ + B₁ * v at hco
    have hεK := mul_le_mul_of_nonneg_left hh hε.le
    change (passageTime ω x y : ℝ) - tangentLine μ t _ (y - x) < _ at hfail
    linarith only [(abs_le.mp hgood).1, hnorm, hmlo, hco, hεK, hfail, herr₁,
      show d * ‖point y - point x‖ = ε * (k * ‖point y - point x‖) by dsimp [d]; ring]
  · have hL : (2 : ℝ) ≤ ((y - x).1 : ℝ) := hs.trans hl
    have hab : x.1 + 2 ≤ y.1 := by
      have H' : (2 : ℤ) ≤ (y - x).1 := by exact_mod_cast hL
      change 2 ≤ y.1 - x.1 at H'
      omega
    have hnear' : |r| ≤ 1 * l := hnear.trans (mul_le_mul_of_nonneg_right hu' hl₀.le)
    have hchart := profileCost_chord_slope_le x y hl₀ hnear'
    rw [abs_div, abs_of_pos hl₀, div_le_iff₀ hl₀] at hchart
    have hvrt := hchart.trans (mul_le_mul_of_nonneg_right (show |t| + 1 ≤ 3 by linarith only [ht])
      hl₀.le)
    apply hb
    right
    have hslope : x.1 + 2 ≤ y.1 ∧ |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 3 * ((y.1 - x.1 : ℤ) : ℝ) :=
      ⟨hab, hvrt⟩
    simp only [Strip, ite_eq_left hslope, mem_ofPred_eq]
    exact hbound₂.trans_lt hstrip'
  · have hnear' : |r| ≤ l :=
      (hnear.trans (mul_le_mul_of_nonneg_right hu' hl₀.le)).trans_eq (one_mul _)
    have hN := profileCost_norm_le_of_close x y rfl rfl hl₀.le ht hnear'
    have hN' : ‖point y - point x‖ ≤ 16 * S := by nlinarith only [hN, hl', hsmall]
    have hbnd := profileCost_bounded_concentration (norm_nonneg _) hN' hS hv hT hM
    change _ ≤ B₂ * v at hbnd
    have hsum : |profileCostFree μ t ω x y - K| ≤ B₂ * v := by
      change |(passageTime ω x y : ℝ) - tangentLine μ t _ (y - x) - K| ≤ _
      rw [hnorm, sub_sub_sub_cancel_right]
      have hnon : 0 ≤ M * Real.sqrt ‖point y - point x‖ * Real.log (2 + ‖point y - point x‖) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [norm_nonneg (point y - point
          x)]))
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp hgood).1, hmlo, hbnd, hnon],
        by linarith only [(abs_le.mp hgood).2, hmhi, hbnd]⟩
    exact (not_lt_of_ge (hsum.trans herr₂)) hfail

end FPPCurvature
