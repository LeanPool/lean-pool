/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import LeanPool.FPPFluctuations.Arr.Line
import LeanPool.FPPFluctuations.Tube.Ratio
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.ExistsNearOptimal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Restricting the intermediate crossing in prelimit composition

The trial value in the tube estimate is enlarged by a fixed factor so one
horizontal pair of cells covers both endpoint boxes.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set Metric
open FPPFluctuations.Strip FPPFluctuations.Cells FPPFluctuations.Tube FPPFluctuations.Record
open scoped ENNReal Topology

namespace FPPFluctuations.Arr

universe u

private noncomputable def widthRatio (d : ℝ) : ℝ := Real.sqrt (d * d ^ rhoExp)

private theorem rhoExp_pos : 0 < rhoExp := by norm_num [rhoExp]

private theorem widthRatio_pos {d : ℝ} (hd : 0 < d) : 0 < widthRatio d :=
  Real.sqrt_pos.2 (mul_pos hd (Real.rpow_pos_of_pos hd _))

private theorem widthRatio_mono {d e : ℝ} (hd : 0 ≤ d) (hde : d ≤ e) :
    widthRatio d ≤ widthRatio e :=
  Real.sqrt_le_sqrt (mul_le_mul hde (Real.rpow_le_rpow hd hde rhoExp_pos.le)
    (Real.rpow_nonneg hd _) (hd.trans hde))

private theorem widen_trialScale (X : Setting.{u} 1) {L A c : ℝ} (h : TrialScale X L A)
    (hc : 1 ≤ c) : TrialScale X L (c ^ 2 * A) := by
  have hc' : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have hA : 0 ≤ A := (Real.rpow_nonneg (zero_le_one.trans h.1) _).trans h.2.1
  have hle : A ≤ c ^ 2 * A := le_mul_of_one_le_left hA hc'
  refine ⟨h.1, h.2.1.trans hle, fun s hs hsl => (h.2.2 s hs hsl).trans ?_⟩
  exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg
    (div_nonneg (zero_le_one.trans hs) (zero_le_one.trans h.1)) _)

private theorem widened_trialW {L A c d : ℝ} (hL : 0 < L) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    trialW L (c ^ 2 * A) (d * L) = c * widthRatio d * arrW L A := by
  rw [trialW, trialQ, mul_div_cancel_right₀ _ hL.ne']
  have he : d * L * (d ^ rhoExp * (c ^ 2 * A)) = c ^ 2 * (d * d ^ rhoExp) * (L * A) := by ring
  rw [he, Real.sqrt_mul (mul_nonneg (sq_nonneg c) (mul_nonneg hd (Real.rpow_nonneg hd _))),
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, widthRatio, arrW]

private theorem abs_trv_le_infDist_horizontal (t s : ℝ) (p : Pt 1) :
    |trv p| ≤ infDist p (line[ℝ, pt t 0, pt s 0] : Set (Pt 1)) := by
  apply (le_infDist ⟨_, left_mem_affineSpan_pair ℝ (pt t 0) (pt s 0)⟩).mpr
  intro q hq
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  rw [tube_lineMap_pt, mul_zero, mul_zero, add_zero]
  simpa only [tube_trv_pt, sub_zero] using
    (tube_dist_bounds p (pt ((1 - r) * t + r * s) 0)).2.1

private theorem crossing_prelim_le (X : Setting.{u} 1) (ω : X.Ω) {L A u w v x y z η : ℝ}
    (hA : 0 < A) (hηA : 1 ≤ η * A)
    (hcost : X.passTime ω (pt (u * L) (x * arrW L A)) (pt (w * L) (z * arrW L A)) +
      X.passTime ω (pt (w * L) (z * arrW L A)) (pt (v * L) (y * arrW L A)) ≤
      X.passTime ω (pt (u * L) (x * arrW L A)) (pt (v * L) (y * arrW L A)) + 1) :
    prelimReal X L A ω u w (x, z) + prelimReal X L A ω w v (z, y) ≤
      prelimReal X L A ω u v (x, y) + η := by
  simp only [prelimReal, ← add_div]
  apply le_of_mul_le_mul_right ?_ hA
  rw [div_mul_cancel₀ _ hA.ne']
  have hcancel (T : ℝ) : ((T - (v - u) * L) / A + η) * A = T - (v - u) * L + η * A := by
    rw [add_mul, div_mul_cancel₀ _ hA.ne']
  rw [hcancel]
  linarith only [hcost, hηA]

/-- The crossing of an intermediate vertical line can be restricted to `[−K, K]` (l.284, from
`tube` and `exists_cross_of_isOneOptimal`; the tolerance `1/A` is absorbed into `η`). -/
theorem comp_confine_of_trialScale (m M : ℝ) : ∀ d₀ d₁ N η ε : ℝ, 0 < d₀ → d₀ ≤ d₁ → 0 < η →
    0 < ε → ∃ K ε₀ L₀ : ℝ, 0 ≤ K ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ u w v : ℝ, u < w → w < v → d₀ ≤ v - u → v - u ≤ d₁ →
      X.P {ω | ∃ x y : ℝ, |x| ≤ N ∧ |y| ≤ N ∧ prelimReal X L A ω u v (x, y) + η <
        ⨅ z : Set.Icc (-K) K,
          (prelimReal X L A ω u w (x, z) + prelimReal X L A ω w v ((z : ℝ), y))} ≤
        ENNReal.ofReal ε := by
  intro d₀ d₁ N η ε hd hdd hη hε
  obtain ⟨C, c₀, εt, Lt, hc₀, hεt, htube⟩ := tube_of_trialScale_ratio.{u} m M d₀ d₁ hd hdd
  have hlim : Tendsto (fun H : ℝ => C * Real.exp (-(c₀ * H ^ 2))) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop (α := ℝ) (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop hc₀
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    hh).const_mul C
  obtain ⟨H, htail, hH⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨La, hLa⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop rhoExp_pos) (1 / η)
  let c := max 1 (2 * N / widthRatio d₀)
  have hc : 1 ≤ c := le_max_left _ _
  have hc' : 0 < c := zero_lt_one.trans_le hc
  let K := H * (c * widthRatio d₁)
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans hH)
    (mul_nonneg hc'.le (Real.sqrt_nonneg _))
  refine ⟨K, εt / c ^ 2, max La Lt, hK, div_pos hεt (sq_pos_of_pos hc'), ?_⟩
  intro X hnorm hm hρ L A hL₀ htrial hAL u w v huw hwv hdur₀ hdur₁
  have hL : 0 < L := zero_lt_one.trans_le htrial.1
  have hA : 0 < A := (Real.rpow_pos_of_pos hL _).trans_le htrial.2.1
  have hηA : 1 ≤ η * A := by
    rw [mul_comm, ← div_le_iff₀ hη]
    exact (hLa L ((le_max_left _ _).trans hL₀)).trans htrial.2.1
  let W := arrW L A
  have hW : 0 < W := Real.sqrt_pos.2 (mul_pos hL hA)
  let s := (v - u) * L
  have hvs : u * L + s = v * L := by dsimp [s]; ring
  have hs : 0 ≤ s := mul_nonneg (hd.le.trans hdur₀) hL.le
  let A' := c ^ 2 * A
  have hA'L : A' ≤ εt * L := by
    change c ^ 2 * A ≤ εt * L
    have h := mul_le_mul_of_nonneg_left hAL (sq_nonneg c)
    rwa [← mul_assoc, mul_div_cancel₀ _ (sq_pos_of_pos hc').ne'] at h
  have ht := htube X hnorm hm hρ L A' ((le_max_right _ _).trans hL₀)
    (widen_trialScale X htrial hc) hA'L s
    (mul_le_mul_of_nonneg_right hdur₀ hL.le) (mul_le_mul_of_nonneg_right hdur₁ hL.le)
    (u * L) 0 0 H (by simpa only [sub_self, abs_zero] using hs) hH
  have hwidth : trialW L A' s = c * widthRatio (v - u) * W :=
    widened_trialW hL hc'.le (hd.le.trans hdur₀)
  have hcover : 2 * N * W ≤ trialW L A' s := by
    rw [hwidth]
    apply mul_le_mul_of_nonneg_right _ hW.le
    calc
      2 * N ≤ c * widthRatio d₀ := (div_le_iff₀ (widthRatio_pos hd)).mp (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (widthRatio_mono hd.le hdur₀) hc'.le
  have hwidthK : H * trialW L A' s ≤ K * W := by
    rw [hwidth, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (widthRatio_mono
        (hd.le.trans hdur₀) hdur₁) hc'.le) (zero_le_one.trans hH)) hW.le
  refine (measure_mono ?_).trans (ht.trans (ENNReal.ofReal_le_ofReal (by simpa only [neg_mul] using
  htail.le)))
  rintro ω ⟨x, y, hx, hy, hbad⟩
  let a := pt (u * L) (x * W)
  let b := pt (v * L) (y * W)
  have hmem {z : ℝ} (hz : |z| ≤ N) (t : ℝ) : pt t (z * W) ∈ vseg t 0 (trialW L A' s) := by
    refine ⟨rfl, ?_⟩
    rw [tube_trv_pt, sub_zero, abs_mul, abs_of_pos hW]
    have h := mul_le_mul_of_nonneg_right hz hW.le
    linarith only [h, hcover]
  rw [hvs]
  obtain ⟨γ, hγ⟩ := Proofs.SlabComparison.exists_oneOptimal X ω a b
  obtain ⟨t, htI, htlon, hcost⟩ := exists_cross_of_isOneOptimal X ω
    (mul_le_mul_of_nonneg_right huw.le hL.le) (mul_le_mul_of_nonneg_right hwv.le hL.le) hγ
  refine ⟨a, hmem hx _, b, hmem hy _, γ, hγ, t, htI, ?_⟩
  let z := trv (γ.toFun t) / W
  have hz : z * W = trv (γ.toFun t) := div_mul_cancel₀ _ hW.ne'
  have hp : pt (w * L) (z * W) = γ.toFun t := by rw [hz, ← htlon, tube_pt_eta]
  by_contra! hclose
  have hzK : |z| ≤ K := by
    rw [abs_div, abs_of_pos hW, div_le_iff₀ hW]
    exact (abs_trv_le_infDist_horizontal _ _ _).trans (hclose.trans hwidthK)
  let q : Icc (-K) K := ⟨z, abs_le.mp hzK⟩
  let F (z : Icc (-K) K) := prelimReal X L A ω u w (x, z) + prelimReal X L A ω w v (z, y)
  have hlower : BddBelow (range F) := by
    refine ⟨prelimReal X L A ω u v (x, y), forall_mem_range.mpr fun p => ?_⟩
    have h := Infra.TimeConstant.setting_passTime_triangle X ω a (pt (w * L) (p * W)) b
    dsimp only [F, prelimReal]
    rw [← add_div, div_le_div_iff_of_pos_right hA]
    unfold a b W at h
    linarith only [h]
  have hq : F q ≤ prelimReal X L A ω u v (x, y) + η := by
    apply crossing_prelim_le X ω hA hηA
    change X.passTime ω a (pt (w * L) (z * W)) + X.passTime ω (pt (w * L) (z * W)) b ≤ _
    rwa [hp]
  exact (not_lt_of_ge ((ciInf_le hlower q).trans hq)) hbad

end FPPFluctuations.Arr
