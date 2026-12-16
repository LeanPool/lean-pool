/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Upper.Local.FarShape
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Tail
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Classical concentration on the far range of the adapted chart. -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private theorem upper_local_far_concentration {C α J : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hJ : 1 ≤ J) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R r : ℝ}, 0 ≤ R → r ≤ J * R →
      C * (Real.sqrt (r * (δ * R)) + δ * R) ≤ α * R := by
  let d := min 1 (α / (C * (J + 1)))
  have hd : 0 < d := lt_min one_pos (div_pos hα (by positivity))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdα : C * (J + 1) * d ≤ α := by
    have hh := (le_div_iff₀ (show 0 < C * (J + 1) by positivity)).mp
      (min_le_right 1 (α / (C * (J + 1))))
    change d * (C * (J + 1)) ≤ α at hh
    rwa [mul_comm]
  refine ⟨d ^ 2, by positivity, ?_⟩
  intro R r hR hrR
  have hroot : Real.sqrt (r * (d ^ 2 * R)) ≤ J * d * R := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ J * d * R)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (J * R) * (d ^ 2 * R) := mul_le_mul_of_nonneg_right hrR (by positivity)
      _ ≤ (J * d * R) ^ 2 := by
        have hJ₀ := zero_le_one.trans hJ
        have hJJ : J ≤ J ^ 2 := by nlinarith only [mul_nonneg hJ₀ (sub_nonneg.mpr hJ)]
        have hh := mul_le_mul_of_nonneg_right hJJ (show 0 ≤ d ^ 2 * R ^ 2 by positivity)
        nlinarith only [hh]
  have hdd : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
  calc
    _ ≤ C * (J * d * R + d * R) :=
      mul_le_mul_of_nonneg_left (add_le_add hroot (mul_le_mul_of_nonneg_right hdd hR)) hC.le
    _ = C * (J + 1) * d * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hdα hR

private theorem upper_local_far_site {σ : ℤ} {n t w H Cw : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hσ : |(σ : ℝ)| ≤ 1) (ht : |t| ≤ 1) (hlam : 1 ≤ 1 + σ * t)
    (hwn : w ≤ Cw * n) {q : Vertex 1} (hR : |upperAdaptedR σ n t q| ≤ H) :
    |(q.1 : ℝ)| + |(q.2 0 : ℝ)| ≤
      2 * H * n + 2 * Cw * n * |upperAdaptedY σ n t w q| := by
  have hlam₀ := zero_lt_one.trans_le hlam
  obtain ⟨hx, hy⟩ := upper_local_coordinates σ hn.ne' hw.ne' hlam₀.ne' q
  let r := upperAdaptedR σ n t q
  let d := w / (1 + (σ : ℝ) * t) * upperAdaptedY σ n t w q
  have hd : |d| ≤ Cw * n * |upperAdaptedY σ n t w q| := by
    dsimp only [d]
    rw [abs_mul, abs_of_pos (div_pos hw hlam₀)]
    exact mul_le_mul_of_nonneg_right ((div_le_self hw.le hlam).trans hwn) (abs_nonneg _)
  rw [mul_assoc (σ : ℝ)] at hx
  rw [mul_assoc t n] at hy
  change (q.1 : ℝ) = n * r - σ * d at hx
  change (q.2 0 : ℝ) = t * (n * r) + d at hy
  rw [hx, hy]
  have hnr := mul_le_mul_of_nonneg_left hR hn.le
  have h1 := abs_sub (n * r) ((σ : ℝ) * d)
  have h2 := abs_add_le (t * (n * r)) d
  rw [abs_mul n r, abs_of_pos hn, abs_mul (σ : ℝ) d] at h1
  rw [abs_mul t (n * r), abs_mul n r, abs_of_pos hn] at h2
  have h3 := mul_le_mul_of_nonneg_right hσ (abs_nonneg d)
  have h4 := mul_le_mul_of_nonneg_right ht (mul_nonneg hn.le (abs_nonneg r))
  linarith only [h1, h2, h3, h4, hd, hnr]

theorem upper_local_far_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {H Cw cq κ ε q₀ : ℝ}
    (hH : 0 < H) (hCw : 0 < Cw) (_hcq : 0 < cq) (hκ : 0 < κ) (hε : 0 < ε) (hq₀ : 0 < q₀) :
    ∃ T B b N : ℝ, 1 ≤ T ∧ 0 < B ∧ 0 < b ∧ ∀ (σ : ℤ) {n t Q w p c : ℝ},
      1 ≤ n → N ≤ n → q₀ ≤ Q → 0 < w → cq * Q ≤ w → w ≤ Cw * n →
      |(σ : ℝ)| ≤ 1 → 1 ≤ 1 + σ * t → 1 + σ * t ≤ 2 → |t| ≤ 1 →
      |upperForm μ t p (point (corVtx σ 0 1))| ≤ corVertical μ σ - κ →
      c ≤ κ * cq / 16 → ∀ (o : Vertex 1) (l : ℝ), 0 ≤ l →
      P {ω | ∃ q₁ q₂ : Vertex 1,
        (-H ≤ upperAdaptedR σ n t (q₁ - o) ∧
          upperAdaptedR σ n t (q₁ - o) ≤ upperAdaptedR σ n t (q₂ - o) ∧
          upperAdaptedR σ n t (q₂ - o) ≤ H) ∧
        T * n < (w / (1 + σ * t)) *
          |upperAdaptedY σ n t w (q₂ - o) - upperAdaptedY σ n t w (q₁ - o)| ∧
        ((passageTime ω q₁ q₂ : ℝ) - upperForm μ t p (point (q₂ - q₁))) / Q <
          c * |upperAdaptedY σ n t w (q₂ - o) - upperAdaptedY σ n t w (q₁ - o)| -
          ε * (|upperAdaptedY σ n t w (q₁ - o)| + |upperAdaptedY σ n t w (q₂ - o)|) - l} ≤
        ENNReal.ofReal (B * Real.exp (-(b * (1 + l) ^ (1 / 4 : ℝ)))) := by
  obtain ⟨T, hT, hshape⟩ := upper_local_far_scale μ hH hκ
  obtain ⟨C, hC, htail⟩ := measure_abs_passageTime_sub_integral_gt_le F hF.assumptionW
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hF.assumptionW
  let α := min (κ / 8) (min (q₀ * ε) q₀)
  have hα : 0 < α := lt_min (by positivity) (lt_min (by positivity) hq₀)
  have hακ : α ≤ κ / 8 := min_le_left _ _
  have hαε : α ≤ q₀ * ε := (min_le_right _ _).trans (min_le_left _ _)
  have hαq : α ≤ q₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ, hconc⟩ := upper_local_far_concentration hC hα
    (show 1 ≤ 4 * H + 2 by linarith only [hH])
  let J := 4 * H + 2 * Cw + 2
  have hJ : 1 ≤ J := by dsimp [J]; linarith only [hH, hCw]
  let b₀ := δ / J
  have hb₀ : 0 < b₀ := div_pos hδ (zero_lt_one.trans_le hJ)
  obtain ⟨B, hB, hsum⟩ := upper_local_sum_mesh P one_pos hb₀
  refine ⟨T, B, b₀ / 3 / 3, δ⁻¹, hT, hB, by positivity, ?_⟩
  intro σ n t Q w p c hn hN hQ hw hqw hwn hσ hlam hlam' ht hstrict hc o l hl
  have hn₀ := zero_lt_one.trans_le hn
  have hQ₀ := hq₀.trans_le hQ
  let w' := w / (1 + (σ : ℝ) * t)
  have hw' : 0 < w' := div_pos hw (zero_lt_one.trans_le hlam)
  let r (q : Vertex 1) := upperAdaptedR σ n t (q - o)
  let Y (q : Vertex 1) := upperAdaptedY σ n t w (q - o)
  let E (i j k m : ℤ) : Set (Config 1) :=
    let q₁ := o + vtx i j
    let q₂ := o + vtx k m
    {ω | (-H ≤ r q₁ ∧ r q₁ ≤ r q₂ ∧ r q₂ ≤ H) ∧ T * n < w' * |Y q₂ - Y q₁| ∧
      ((passageTime ω q₁ q₂ : ℝ) - upperForm μ t p (point (q₂ - q₁))) / Q <
        c * |Y q₂ - Y q₁| - ε * (|Y q₁| + |Y q₂|) - l}
  refine (measure_mono ?_).trans (hsum l hl E fun i j k m => ?_)
  · rintro ω ⟨q₁, q₂, h⟩
    have hv (q : Vertex 1) : vtx (q - o).1 ((q - o).2 0) = q - o := by
      apply Prod.ext
      · rfl
      · ext i
        fin_cases i
        rfl
    refine mem_iUnion.mpr ⟨(q₁ - o).1, mem_iUnion.mpr ⟨(q₁ - o).2 0,
      mem_iUnion.mpr ⟨(q₂ - o).1, mem_iUnion.mpr ⟨(q₂ - o).2 0, ?_⟩⟩⟩⟩
    have ho (q : Vertex 1) : o + (q - o) = q := by abel
    simpa only [E, hv, ho, mem_ofPred_eq, r, Y, w'] using h
  let q₁ := o + vtx i j
  let q₂ := o + vtx k m
  let D := w' * |Y q₂ - Y q₁|
  let S := |Y q₁| + |Y q₂|
  let R := n + D + l + S
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hS₀ : 0 ≤ S := by dsimp [S]; positivity
  have hnR : n ≤ R := by dsimp [R]; linarith only [hD₀, hl, hS₀]
  have hR : 1 ≤ R := hn.trans hnR
  by_cases hdom : (-H ≤ r q₁ ∧ r q₁ ≤ r q₂ ∧ r q₂ ≤ H) ∧ T * n < D
  swap
  · have he : E i j k m = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      exact fun _ h => hdom ⟨h.1, h.2.1⟩
    rw [he, measure_empty]
    exact zero_le
  obtain ⟨⟨h₁, h₁₂, h₂⟩, hfar⟩ := hdom
  obtain ⟨hgap, hnorm, hne⟩ :=
    hshape σ hn₀ hw hσ hlam ht hstrict o q₁ q₂ h₁ h₁₂ h₂
      (by change T * n < |w' * (Y q₂ - Y q₁)|
          rwa [abs_mul, abs_of_pos hw'])
  change κ / 4 * (n + |w' * (Y q₂ - Y q₁)|) ≤ _ at hgap
  change _ ≤ (4 * H + 2) * (n + |w' * (Y q₂ - Y q₁)|) at hnorm
  rw [abs_mul, abs_of_pos hw'] at hgap hnorm
  have hnorm' : ‖point (q₂ - q₁)‖ ≤ (4 * H + 2) * R :=
    hnorm.trans (mul_le_mul_of_nonneg_left (by dsimp [R]; linarith only [hl,hS₀]) (by positivity))
  have hv : 1 ≤ δ * R := by
    rw [← mul_inv_cancel₀ hδ.ne']
    exact mul_le_mul_of_nonneg_left (hN.trans hnR) hδ.le
  have hmean' := (hmean P hP μ hμ q₁ q₂ hne).1
  rw [← point_sub] at hmean'
  have hcD : Q * (c * |Y q₂ - Y q₁|) ≤ κ / 8 * D := by
    have he := (div_mul_cancel₀ w (zero_lt_one.trans_le hlam).ne')
    change w' * (1 + (σ : ℝ) * t) = w at he
    have htwo : w ≤ 2 * w' := by
      rw [← he]
      linarith only [mul_le_mul_of_nonneg_left hlam' hw'.le]
    have hco : Q * c ≤ κ / 8 * w' := calc
      _ ≤ Q * (κ * cq / 16) := mul_le_mul_of_nonneg_left hc hQ₀.le
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left (hqw.trans htwo) (show 0 ≤ κ / 16 by positivity),
          show Q * (κ * cq / 16) = (κ / 16) * (cq * Q) by ring]
    simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_right hco (abs_nonneg (Y q₂ - Y q₁))
  have hdev : α * R ≤ κ / 8 * (n + D) + Q * ε * S + Q * l := by
    have ha := mul_le_mul_of_nonneg_right hακ (add_nonneg hn₀.le hD₀)
    have hb := mul_le_mul_of_nonneg_right
      (hαε.trans (mul_le_mul_of_nonneg_right hQ hε.le)) hS₀
    have hc' := mul_le_mul_of_nonneg_right (hαq.trans hQ) hl
    dsimp only [R]
    linarith only [ha, hb, hc', show α * (n + D + l + S) = α * (n + D) + α * l + α * S by ring]
  have hsub : E i j k m ⊆ {ω | C * (Real.sqrt (‖point q₂ - point q₁‖ * (δ * R)) + δ * R) <
      |(passageTime ω q₁ q₂ : ℝ) - ∫ ω', (passageTime ω' q₁ q₂ : ℝ) ∂P|} := by
    intro ω hω
    have hh := (div_lt_iff₀ hQ₀).1 hω.2.2
    have hs : α * R < -((passageTime ω q₁ q₂ : ℝ) -
        ∫ ω', (passageTime ω' q₁ q₂ : ℝ) ∂P) := by
      change ((passageTime ω q₁ q₂ : ℝ) - upperForm μ t p (point (q₂ - q₁))) <
        (c * |Y q₂ - Y q₁| - ε * S - l) * Q at hh
      change κ / 4 * (n + D) ≤ _ at hgap
      linarith only [hh, hmean', hgap, hdev, hcD, mul_nonneg (show 0 ≤ κ / 8 by positivity) hn₀.le,
        show (c * |Y q₂ - Y q₁| - ε * S - l) * Q =
          Q * (c * |Y q₂ - Y q₁|) - Q * ε * S - Q * l by ring]
    rw [← point_sub]
    exact (hconc (zero_le_one.trans hR) hnorm').trans_lt (hs.trans_le (neg_le_abs _))
  refine ((measure_mono hsub).trans (htail P hP q₁ q₂ hne _ hv)).trans ?_
  have hi := upper_local_far_site hn₀ hw hσ ht hlam hwn (q := q₁ - o)
    (abs_le.mpr ⟨h₁, h₁₂.trans h₂⟩)
  have hj := upper_local_far_site hn₀ hw hσ ht hlam hwn (q := q₂ - o)
    (abs_le.mpr ⟨h₁.trans h₁₂, h₂⟩)
  have hp₁ : q₁ - o = vtx i j := by dsimp [q₁]; abel
  have hp₂ : q₂ - o = vtx k m := by dsimp [q₂]; abel
  have hi' : |(i : ℝ)| + |(j : ℝ)| ≤ 2 * H * n + 2 * Cw * n * |Y q₁| := by
    simpa only [hp₁, vtx, Y] using hi
  have hj' : |(k : ℝ)| + |(m : ℝ)| ≤ 2 * H * n + 2 * Cw * n * |Y q₂| := by
    simpa only [hp₂, vtx, Y] using hj
  let U := 1 + l + |(i : ℝ)| + |(j : ℝ)| + |(k : ℝ)| + |(m : ℝ)|
  have hR₂ : R ≤ R ^ 2 := by nlinarith only [mul_nonneg (zero_le_one.trans hR) (sub_nonneg.mpr hR)]
  have hSR : S ≤ R := by dsimp [R]; linarith only [hn, hl, hD₀]
  have hlR : l ≤ R := by dsimp [R]; linarith only [hn, hD₀, hS₀]
  have hmul := mul_le_mul hnR hSR hS₀ (zero_le_one.trans hR)
  have hu : U ≤ J * R ^ 2 := by
    dsimp only [U, J]
    have hsum' : |(i : ℝ)| + |(j : ℝ)| + |(k : ℝ)| + |(m : ℝ)| ≤
        4 * H * n + 2 * Cw * (n * S) := by dsimp [S]; linarith only [hi', hj']
    nlinarith only [hsum', mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * Cw by positivity),
      mul_le_mul_of_nonneg_left (hnR.trans hR₂) (show 0 ≤ 4 * H by positivity), hR, hR₂, hlR]
  have hsqrt : U ^ (1 / 4 : ℝ) ≤ J * R := by
    have hJR : 1 ≤ J * R := one_le_mul_of_one_le_of_one_le hJ hR
    have hU : U ≤ (J * R) ^ 2 := hu.trans (by
      have hh := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        (zero_le_one.trans hJ) hJ) (sq_nonneg R)
      nlinarith only [hh])
    calc
      _ ≤ ((J * R) ^ (2 : ℕ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow
        (by dsimp [U]; positivity) hU (by norm_num)
      _ = (J * R) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast_mul (zero_le_one.trans hJR)]
        norm_num
      _ ≤ _ := by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hJR (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hrate := mul_le_mul_of_nonneg_left hsqrt hb₀.le
  have hEq : b₀ * (J * R) = δ * R := by
    dsimp [b₀]
    rw [← mul_assoc, div_mul_cancel₀ _ (zero_lt_one.trans_le hJ).ne']
  rw [hEq] at hrate
  simpa only [one_mul] using ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hrate))

end FPPCurvature
