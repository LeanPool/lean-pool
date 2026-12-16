/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Marks.Old.Connections
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! The upper interval test on a short chord has a uniform logarithmic cost budget. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Bounding the two logarithms of the interval error on a channel chord. -/
theorem old_channel_testError_le (μ : PtNorm 1) (t : ℝ) {C K Hc s l hI : ℝ}
    (hC : 0 < C) (hlog : 1 ≤ Real.log K) (hK : 1 ≤ K) (hHc : 0 ≤ Hc)
    (hl : 0 < l) (hsl : s / 4 ≤ l) (hI₀ : 0 ≤ hI) (hIs : hI ≤ K * s)
    (hw : scaleW μ s t / 4 ≤ scaleW μ l t)
    {x y : Vertex 1} (hx : |lineOffset t 0 x| ≤ (Hc + 1) * K * scaleW μ s t)
    (hy : |lineOffset t 0 y| ≤ (Hc + 1) * K * scaleW μ s t) :
    testError μ t 0 C (Real.log K) hI l x y ≤
      (C * (3 + Real.log 6 + Real.log (2 + 8 * (Hc + 1))) ^ C) *
        Real.log K ^ C * scaleR μ l t := by
  let W := scaleW μ l t
  let H := 2 + 8 * (Hc + 1)
  have hW : 0 < W := scaleW_pos μ hl t
  have hH : 1 ≤ H := by dsimp [H]; linarith only [hHc]
  have hwidth : scaleW μ s t ≤ 4 * W := by linarith only [hw]
  have hq : hI / l ≤ 4 * K := (div_le_iff₀ hl).mpr
    (hIs.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsl (show 0 ≤ K by linarith only
      [hK])]))
  have hlen : 2 + hI / l ≤ 6 * K := by linarith only [hq, hK]
  have hH₁ : 2 ≤ profileH μ t 0 l x y := by
    exact le_add_of_nonneg_right (div_nonneg (by positivity) hW.le)
  have hprof : profileH μ t 0 l x y ≤ H * K := by
    have hc : 0 ≤ (Hc + 1) * K := by positivity
    have ht := mul_le_mul_of_nonneg_left hwidth hc
    have hm : (|lineOffset t 0 x| + |lineOffset t 0 y|) / W ≤ 8 * (Hc + 1) * K := by
      apply (div_le_iff₀ hW).mpr
      linarith only [hx, hy, ht]
    change 2 + (|lineOffset t 0 x| + |lineOffset t 0 y|) / W ≤ H * K
    dsimp [H]
    linarith only [hm, hK]
  have hlenpos : 0 < 2 + hI / l := by positivity
  have hlLog := Real.log_le_log hlenpos hlen
  rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) (by linarith only [hK])] at hlLog
  have hhLog := Real.log_le_log (by linarith only [hH₁]) hprof
  rw [Real.log_mul (by linarith only [hH]) (by linarith only [hK])] at hhLog
  have hbase : 0 ≤ Real.log K + Real.log (2 + hI / l) + Real.log (profileH μ t 0 l x y) :=
    add_nonneg (add_nonneg (Real.log_nonneg hK)
      (Real.log_nonneg (by linarith only [div_nonneg hI₀ hl.le]))) (Real.log_nonneg (by linarith
        only [hH₁]))
  have hconst : 0 ≤ Real.log 6 + Real.log H :=
    add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg hH)
  have hle : Real.log K + Real.log (2 + hI / l) + Real.log (profileH μ t 0 l x y) ≤
      (3 + Real.log 6 + Real.log H) * Real.log K := by
    have h := le_mul_of_one_le_right hconst hlog
    linarith only [hlLog, hhLog, h]
  unfold testError
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hbase hle hC.le) hC.le |>.trans_eq ?_) ?_
  · rw [Real.mul_rpow (by linarith only [hconst]) (Real.log_nonneg hK)]
    ring
  · have hq : 0 < scaleW μ l t := hW
    unfold scaleW at hq
    exact Real.sSup_nonneg fun _ hn => hn.1.le

/-- An upper test with its profile and error bounded in units of the short scale. -/
theorem old_cut_tests_budget (μ : PtNorm 1) (t : ℝ) {L ℓ : ℕ} (hL : 2 ≤ L)
    {s c u C K Hc B p Cp M U : ℝ} {ω : Config 1}
    (htest : IntervalTests μ t 0 L 0 ℓ c u (1 / 2) C (Real.log K) ω)
    (hC : 0 < C) (hK : 1 ≤ K) (hlog : 1 ≤ Real.log K) (hHc : 0 ≤ Hc)
    (hB : 0 ≤ B) (hp : 0 ≤ p) (hCp : 0 ≤ Cp) (hM : 0 ≤ M)
    (hs : 0 < s) (hI : (ℓ : ℝ) * L ≤ K * s)
    (hBudget : ((3 / 2) * Cp * (1 + 4 * (2 * B + 1)) ^ p +
      C * (3 + Real.log 6 + Real.log (2 + 8 * (Hc + 1))) ^ C * Real.log K ^ C) * M + 1 ≤ U - 1)
    (hscale : ∀ l : ℝ, s / 4 ≤ l → l ≤ s →
      0 < scaleR μ l t ∧ scaleR μ l t ≤ M * scaleR μ s t ∧ scaleW μ s t / 4 ≤ scaleW μ l t ∧
        (2 * B + 1) * scaleW μ l t / l ≤ u / 4)
    (hprofile : ∀ l : ℝ, s / 4 ≤ l → l ≤ s → ∀ w : ℝ,
      profileK μ t l w ≤ Cp * (1 + |w| / scaleW μ l t) ^ p * scaleR μ l t)
    (i j y v : ℤ) (hi : 0 ≤ i) (hj : j ≤ ℓ) (hlo : s / 4 ≤ ((j : ℝ) - i) * L)
    (hhi : ((j : ℝ) - i) * L ≤ s)
    (hx : |lineOffset t 0 (cutSite L i y)| ≤ (Hc + 1) * K * scaleW μ s t)
    (hy : |lineOffset t 0 (cutSite L j v)| ≤ (Hc + 1) * K * scaleW μ s t)
    (hyx : |lineOffset t 0 (cutSite L j v - cutSite L i y)| ≤ (2 * B + 1) * scaleW μ s t) :
    ∃ π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j v),
      IsLayeredWalk L i j π ∧ reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        (U - 1) * scaleR μ s t := by
  let l := ((j : ℝ) - i) * L
  let d := lineOffset t 0 (cutSite L j v - cutSite L i y)
  let F := (3 / 2) * Cp * (1 + 4 * (2 * B + 1)) ^ p +
      C * (3 + Real.log 6 + Real.log (2 + 8 * (Hc + 1))) ^ C * Real.log K ^ C
  have hl : 0 < l := (by linarith only [hs] : 0 < s / 4).trans_le hlo
  have hL' : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hij : i < j := by
    by_contra! h
    have h' : (j : ℝ) ≤ i := by exact_mod_cast h
    exact hl.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hL')
  obtain ⟨hq, hq', hw, hu⟩ := hscale l hlo hhi
  have hwpos : 0 < scaleW μ l t := scaleW_pos μ hl t
  have hratio : |d| / scaleW μ l t ≤ 4 * (2 * B + 1) := by
    apply (div_le_iff₀ hwpos).mpr
    have h := mul_le_mul_of_nonneg_left (show scaleW μ s t ≤ 4 * scaleW μ l t by linarith only [hw])
      (show 0 ≤ 2 * B + 1 by linarith only [hB])
    linarith only [hyx, h]
  have hangle : |d| ≤ u * l := by
    have h := (div_le_iff₀ hl).mp hu
    have h' := (div_le_iff₀ hwpos).mp hratio
    linarith only [h, h']
  have hKbound := (hprofile l hlo hhi d).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (add_le_add_right hratio 1) hp) hCp) hq.le)
  have he := old_channel_testError_le μ t hC hlog hK hHc hl hlo (by positivity) hI hw hx hy
  have hlog₆ := Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)
  have hlogH := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 8 * (Hc + 1) by linarith only [hHc])
  have hlogK := Real.log_nonneg hK
  have hf : 0 ≤ F := by dsimp [F]; positivity
  have hQ : 0 < scaleR μ s t := pos_of_mul_pos_right (hq.trans_le hq') hM
  have hb : (1 + (1 / 2 : ℝ)) * profileK μ t l d +
      testError μ t 0 C (Real.log K) ((ℓ : ℝ) * L) l (cutSite L i y) (cutSite L j v) ≤
        F * M * scaleR μ s t := by
    calc
      _ ≤ F * scaleR μ l t := by
        dsimp only [F]
        linarith only [hKbound, he]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq' hf
  obtain ⟨π, hπ, hcst⟩ := old_exists_cut_connection hL htest hi hij hj hangle hQ (by
    simpa only [Int.cast_natCast, Int.cast_zero, sub_zero] using hb)
  refine ⟨π, hπ, hcst.trans ?_⟩
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right hBudget hQ.le

end FPPCurvature
