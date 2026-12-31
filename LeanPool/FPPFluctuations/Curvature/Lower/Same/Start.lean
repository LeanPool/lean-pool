/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Pin
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Lower.Dual.Forward
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Free
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Rates
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Shape
import LeanPool.FPPFluctuations.Lattice.PowWidth.Regularity
import LeanPool.FPPFluctuations.Lattice.PowTest.FreeTail
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! The two shifted tilts have optimizing starts beyond the pinned starts (pl:1567–1572). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem same_tilt_price_eq (μ : PtNorm 1) {n : ℕ} (hn : 0 < (n : ℝ))
    (q : ℝ) (a k : ℤ) :
    n * (slopeCost μ (((a : ℝ) - k) / n) - q * (((a : ℝ) - k) / n)) =
      n * slopeCost μ (((a : ℝ) - k) / n) + q * ((k : ℝ) - a) := by
  field_simp
  ring

/-- The integer rounding of a slope (v) has adjusted shape cost within
twice the vertical time constant of the adjusted cost at (v). -/
private theorem same_round_tilt (μ : PtNorm 1) {n : ℕ} (hn₀ : 0 < (n : ℝ))
    (a : ℤ) {q v : ℝ} (hq : |q| ≤ μ.val (pt2 0 1)) :
    ∃ k : ℤ, |((a : ℝ) - k) / n - v| ≤ 1 / n ∧
      n * slopeCost μ (((a : ℝ) - k) / n) + q * ((k : ℝ) - a) ≤
        n * (slopeCost μ v - q * v) + 2 * μ.val (pt2 0 1) := by
  let k := a - ⌊(n : ℝ) * v⌋
  let x := ((a : ℝ) - k) / n
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  have hx : |(a : ℝ) - k - n * v| ≤ 1 := by
    have he : (a : ℝ) - k = (⌊(n : ℝ) * v⌋ : ℝ) := by dsimp [k]; push_cast; ring
    rw [he, abs_le]
    constructor
    · linarith only [Int.lt_floor_add_one ((n : ℝ) * v)]
    · linarith only [Int.floor_le ((n : ℝ) * v)]
  have hx' : |x - v| ≤ 1 / n := by
    dsimp [x]
    rw [div_sub', abs_div, abs_of_pos hn₀]
    · exact div_le_div_of_nonneg_right hx hn₀.le
    · exact hn₀.ne'
  refine ⟨k, hx', ?_⟩
  · rw [← same_tilt_price_eq μ hn₀]
    change n * (slopeCost μ x - q * x) ≤ n * (slopeCost μ v - q * v) + 2 * V
    have hs := (le_abs_self _).trans ((abs_slopeCost_sub_le μ x v).trans
      (mul_le_mul_of_nonneg_left hx' hV))
    have hq' : -(q * (x - v)) ≤ V * (1 / n) := by
      exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul hq hx' (abs_nonneg _) hV)
    have h := mul_le_mul_of_nonneg_left (add_le_add hs hq') hn₀.le
    have hcancel : (n : ℝ) * (V * (1 / n) + V * (1 / n)) = 2 * V := by field_simp; ring
    rw [hcancel] at h
    linarith only [h, show (n : ℝ) * (slopeCost μ x - slopeCost μ v + -(q * (x - v))) =
      n * (slopeCost μ x - q * x) - n * (slopeCost μ v - q * v) by ring]

/-- A strict adjusted-shape advantage beats the free lower error and the
strip upper error on a bounded slope range. The vertical gap excludes the
complement of this range and gives a minimum in that finite range. -/
private theorem same_attained_on_side (μ : PtNorm 1) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (U : ℝ) (_hU : 0 ≤ U) :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ {n : ℕ} (_hn : 8 ≤ n) (ω : Config 1)
      (a j k₀ : ℤ) {q σ Δ : ℝ} (_hq : |q| ≤ μ.val (pt2 0 1) - 3 * κ)
      (_hk₀ : |(a : ℝ) - k₀| ≤ U * n)
      (_hcut : ∀ r : ℝ, (n : ℝ) ≤ r → r ^ (4 / 5 : ℝ) ≤ κ * r)
      (_hlo : ∀ k : ℤ, n * slopeCost μ (((a : ℝ) - k) / n) -
        (n + |(a : ℝ) - k|) ^ (4 / 5 : ℝ) ≤ powEndpointTime n ω k a)
      (_hhi : powEndpointTime n ω k₀ a ≤
        n * slopeCost μ (((a : ℝ) - k₀) / n) + B * (n : ℝ) ^ (4 / 5 : ℝ))
      (_hgap : ∀ k : ℤ, 0 ≤ σ * ((j : ℝ) - k) →
        n * slopeCost μ (((a : ℝ) - k₀) / n) + q * ((k₀ : ℝ) - a) + Δ ≤
          n * slopeCost μ (((a : ℝ) - k) / n) + q * ((k : ℝ) - a))
      (_hΔ : ((1 + (R : ℝ)) ^ (4 / 5 : ℝ) + B) * (n : ℝ) ^ (4 / 5 : ℝ) < Δ),
      ∃ k : ℤ, 0 < σ * ((k : ℝ) - j) ∧
        powLinearCost n q a ω = ((powEndpointTime n ω k a + q * ((k : ℝ) - a) : ℝ) : EReal) := by
  let V := μ.val (pt2 0 1)
  let A := slopeCost μ 0
  let K := A + 2 * U * V + B
  let R := ⌈(K + A + κ + 1) / (2 * κ)⌉₊ + ⌈U⌉₊ + 2
  have hV : 0 ≤ V := apply_nonneg _ _
  have hA : 0 ≤ A := apply_nonneg _ _
  have hR : K + A + κ < 2 * κ * R := by
    have hh := Nat.le_ceil ((K + A + κ + 1) / (2 * κ))
    have hh' := (div_le_iff₀ (show 0 < 2 * κ by positivity)).mp hh
    dsimp only [R]
    push_cast
    nlinarith only [hh', hκ, mul_nonneg hκ.le (Nat.cast_nonneg (α := ℝ) ⌈U⌉₊)]
  refine ⟨R, by dsimp [R]; omega, ?_⟩
  intro n hn ω a j k₀ q σ Δ hq hk₀ hcut hlo hhi hgap hΔ
  have hn₈ : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hn₈]
  let g (k : ℤ) := powEndpointTime n ω k a + q * ((k : ℝ) - a)
  have hqV : |q| ≤ V := hq.trans (by linarith only [hκ])
  have h0 : g k₀ ≤ K * n := by
    have hs := (le_abs_self _).trans (abs_slopeCost_sub_le μ (((a : ℝ) - k₀) / n) 0)
    rw [sub_zero, abs_div, abs_of_pos hn₀] at hs
    have hshape := mul_le_mul_of_nonneg_left hs hn₀.le
    have he : (n : ℝ) * (V * (|(a : ℝ) - k₀| / n)) = V * |(a : ℝ) - k₀| := by field_simp
    have hshape' : (n : ℝ) * slopeCost μ (((a : ℝ) - k₀) / n) ≤ n * A + V * |(a : ℝ) - k₀| := by
      change (n : ℝ) * (_ - A) ≤ _ at hshape
      rwa [he, mul_sub, sub_le_iff_le_add, add_comm] at hshape
    have hpow : (n : ℝ) ^ (4 / 5 : ℝ) ≤ n := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ n by linarith only [hn₈]) (show (4 / 5 : ℝ) ≤ 1 by norm_num)
    have hq₀ : q * ((k₀ : ℝ) - a) ≤ V * |(a : ℝ) - k₀| :=
      (le_abs_self (q * ((k₀ : ℝ) - a))).trans (by
      rw [abs_mul, abs_sub_comm (k₀ : ℝ) a]
      exact mul_le_mul_of_nonneg_right hqV (abs_nonneg _))
    dsimp only [g, K]
    linarith only [hhi, hshape', hq₀, mul_le_mul_of_nonneg_left hk₀ hV,
      mul_le_mul_of_nonneg_left hpow hB]
  have hfar (k : ℤ) (hk : (R : ℝ) * n < |(a : ℝ) - k|) : g k₀ < g k := by
    let x := |(a : ℝ) - k|
    have hnorm := pow_timeConstant_pt2_lower μ (n : ℝ) ((a : ℝ) - k)
    rw [abs_of_pos hn₀] at hnorm
    change V * x - A * n ≤ _ at hnorm
    have hnorm' : μ.val (pt2 (n : ℝ) ((a : ℝ) - k)) =
        n * slopeCost μ (((a : ℝ) - k) / n) := by
      have he : (n : ℝ) • pt2 1 (((a : ℝ) - k) / n) = pt2 (n : ℝ) ((a : ℝ) - k) := by
        rw [apGeom_pt2_smul, mul_one, mul_div_cancel₀ _ hn₀.ne']
      rw [← he, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hn₀]
      rfl
    rw [hnorm'] at hnorm
    have htilt : -((V - 3 * κ) * x) ≤ q * ((k : ℝ) - a) := by
      have ht : |q * ((k : ℝ) - a)| ≤ (V - 3 * κ) * x := by
        rw [abs_mul, abs_sub_comm (k : ℝ) a]
        exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
      linarith only [ht, neg_le_abs (q * ((k : ℝ) - a))]
    have hh := hcut (n + x) (le_add_of_nonneg_right (abs_nonneg _))
    have hbound : 2 * κ * x - (A + κ) * n ≤ g k := by
      dsimp only [g]
      linarith only [hnorm, htilt, hh, hlo k]
    have hR' := mul_lt_mul_of_pos_right hR hn₀
    have hk' := mul_lt_mul_of_pos_left hk (show 0 < 2 * κ by positivity)
    linarith only [h0, hbound, hR', hk']
  let I := Finset.Icc (a - (R : ℤ) * n) (a + (R : ℤ) * n)
  have hmem (k : ℤ) : k ∈ I ↔ |(a : ℝ) - k| ≤ (R : ℝ) * n := by
    rw [Finset.mem_Icc, abs_le]
    constructor
    · rintro ⟨hl, hu⟩
      have hl' : (a : ℝ) - (R : ℝ) * n ≤ k := by exact_mod_cast hl
      have hu' : (k : ℝ) ≤ a + (R : ℝ) * n := by exact_mod_cast hu
      exact ⟨by linarith only [hu'], by linarith only [hl']⟩
    · rintro ⟨hl, hu⟩
      have hl' : (a : ℝ) - (R : ℝ) * n ≤ k := by linarith only [hu]
      have hu' : (k : ℝ) ≤ a + (R : ℝ) * n := by linarith only [hl]
      exact ⟨by exact_mod_cast hl', by exact_mod_cast hu'⟩
  have hkI : k₀ ∈ I := (hmem _).mpr (hk₀.trans (mul_le_mul_of_nonneg_right
    (by
      dsimp [R]
      push_cast
      linarith only [Nat.le_ceil U, Nat.cast_nonneg (α := ℝ) ⌈(K + A + κ + 1) / (2 * κ)⌉₊]) hn₀.le))
  obtain ⟨k, hk, hmin⟩ := I.exists_min_image g ⟨k₀, hkI⟩
  have hg (z : ℤ) : g k ≤ g z := by
    by_cases hz : z ∈ I
    · exact hmin z hz
    · exact (hmin k₀ hkI).trans (hfar z (lt_of_not_ge (fun h => hz ((hmem z).mpr h)))).le
  have hside : 0 < σ * ((k : ℝ) - j) := by
    by_contra hb
    have hwrong : 0 ≤ σ * ((j : ℝ) - k) := by
      rw [← neg_sub, mul_neg, neg_nonneg]
      exact le_of_not_gt hb
    have hd := hgap k hwrong
    have hpot : ((n : ℝ) + |(a : ℝ) - k|) ^ (4 / 5 : ℝ) ≤
        (1 + (R : ℝ)) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (4 / 5 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) hn₀.le]
      exact Real.rpow_le_rpow (by positivity)
        (by rw [add_mul, one_mul]; exact add_le_add_right ((hmem _).mp hk) _) (by norm_num)
    have hle := hg k₀
    dsimp only [g] at hle
    nlinarith only [hd, hle, hhi, hlo k, hpot, hΔ]
  refine ⟨k, hside, ?_⟩
  unfold powLinearCost
  have he (z : ℤ) : (stripTime 0 n ω (vtx 0 z) (vtx n a) : EReal) + ↑(q * ((z : ℝ) - a)) =
      (g z : EReal) := by
    rw [← pow_endpoint_time_coe (by omega : 2 ≤ n), ← EReal.coe_add]
  simp_rw [he]
  exact le_antisymm (iInf_le _ k) (le_iInf fun z => EReal.coe_le_coe_iff.mpr (hg z))

private theorem same_eventually_exp_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r : ℝ in atTop, Real.exp (-(c * r ^ (3 / 5 : ℝ))) ≤ (r ^ (2 : ℕ))⁻¹ ^ (2 : ℕ) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20 / 3) c hc).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5))
  filter_upwards [ht.eventually (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0 : ℝ)] with r hr hr₀
  change (r ^ (3 / 5 : ℝ)) ^ (20 / 3 : ℝ) * Real.exp (-c * r ^ (3 / 5 : ℝ)) ≤ 1 at hr
  rw [← Real.rpow_mul hr₀.le, show (3 / 5 : ℝ) * (20 / 3) = 4 by norm_num] at hr
  have hr₄ : (0 : ℝ) < r ^ (4 : ℕ) := by positivity
  have hh : Real.exp (-(c * r ^ (3 / 5 : ℝ))) ≤ (r ^ (4 : ℕ))⁻¹ := by
    rw [← one_div, le_div_iff₀ hr₄]
    simpa only [Real.rpow_ofNat, neg_mul, mul_comm] using hr
  simpa only [inv_pow, ← pow_mul, Nat.reduceMul] using hh

private theorem same_strip_upper
    (h_measure_stripTime_gt_passageTime_add_le_of_useful :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1))
          [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
          μ)
          (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
            |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
              P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
                    ENNReal.ofReal (C * Real.log n ^ C) <
                  stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
                ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ)
    (T : ℝ) (hT : 0 < T) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∀ k a : ℤ,
      |(a : ℝ) - k| ≤ T * n →
      |deriv (slopeCost μ) (((a : ℝ) - k) / n)| ≤ μ.val (pt2 0 1) - κ →
      P {ω | n * slopeCost μ (((a : ℝ) - k) / n) + B * (n : ℝ) ^ (4 / 5 : ℝ) <
        powEndpointTime n ω k a} ≤ ENNReal.ofReal (B * (n : ℝ)⁻¹ ^ (2 : ℕ)) := by
  obtain ⟨c, R, hc, hR, htail⟩ := pow_measure_free_pair_bad F hU.assumptionW
  obtain ⟨A, hA, ht⟩ := h_measure_stripTime_gt_passageTime_add_le_of_useful F hU P hP μ hμ κ hκ
  obtain ⟨Q, hQ, hcomp⟩ := ht 2
  obtain ⟨S, hS⟩ := eventually_atTop.mp (same_eventually_exp_le hc)
  let K := T + 1
  let B := 1 + K ^ (4 / 5 : ℝ) + A + Q
  have hB : 0 < B := by dsimp [B]; positivity
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := ((isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 4 / 5)).comp_tendsto
    hn).bound zero_lt_one
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hn.eventually_ge_atTop (max R S), hlog]
    with n hn₂ hRS hnlog
  refine ⟨hn₂, fun k a hka hder => ?_⟩
  have hn₂' : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn₂']
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  let d := a - k
  have hd : (d : ℝ) = (a : ℝ) - k := Int.cast_sub ..
  have hv : point (vtx n a) - point (vtx 0 k) = pt2 (n : ℝ) (d : ℝ) := by
    simpa only [d, add_sub_cancel, Int.cast_natCast] using pow_point_vtx_sub (n : ℤ) d k
  have hshape : μ.val (point (vtx n a) - point (vtx 0 k)) =
      n * slopeCost μ (((a : ℝ) - k) / n) := by
    rw [hv, ← hd, ← norm_point_vtx_eq_mul_slopeCost μ n (by omega) d]
    congr 1
  let r := K * (n : ℝ)
  have hrn : (n : ℝ) ≤ r := le_mul_of_one_le_left hn₀.le (by dsimp [K]; linarith only [hT])
  have hr₀ := hn₀.trans_le hrn
  have hr₁ := hn₁.trans hrn
  have hnorm : ‖point (vtx n a) - point (vtx 0 k)‖ ≤ 8 * r := by
    rw [hv]
    refine (pow_norm_pt2_le _ _).trans ?_
    rw [abs_of_nonneg hn₀.le, hd]
    have h := add_le_add_right hka (n : ℝ)
    exact h.trans (by change _ ≤ 8 * ((T + 1) * (n : ℝ));
                      nlinarith only [mul_nonneg hT.le hn₀.le, hn₀.le])
  let δ := r ^ (-1 / 10 : ℝ)
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr₁ (by norm_num)
  have hδ₂ : δ ^ (2 : ℕ) * r = r ^ (4 / 5 : ℝ) := by
    dsimp [δ]
    rw [← Real.rpow_mul_natCast hr₀.le, ← Real.rpow_add_one hr₀.ne']
    norm_num
  have hδ₄ : δ ^ (4 : ℕ) * r = r ^ (3 / 5 : ℝ) := by
    dsimp [δ]
    rw [← Real.rpow_mul_natCast hr₀.le, ← Real.rpow_add_one hr₀.ne']
    norm_num
  let g := n * slopeCost μ (((a : ℝ) - k) / n)
  let L := A * Real.log n ^ A
  let U := (n : ℝ) ^ (4 / 5 : ℝ)
  let E := {ω | r ^ (4 / 5 : ℝ) < |(passageTime ω (vtx 0 k) (vtx n a) : ℝ) - g|}
  let E' := {ω | (passageTime ω (vtx 0 k) (vtx n a) : ℝ≥0∞) + ENNReal.ofReal L <
    stripTime 0 n ω (vtx 0 k) (vtx n a)}
  have hL₀ : 0 ≤ L := mul_nonneg hA.le (Real.rpow_nonneg (Real.log_nonneg hn₁) _)
  have hL : L ≤ A * U := by
    apply mul_le_mul_of_nonneg_left _ hA.le
    simpa only [U, Function.comp_apply, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg hn₀.le (4 / 5 : ℝ)),
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hn₁) A)] using hnlog
  have hE := htail P hP μ hμ r δ ((le_max_left R S).trans (hRS.trans hrn))
    le_rfl hδ₁ (vtx 0 k) (vtx n a) hnorm
  rw [hshape, hδ₂, mul_assoc c, hδ₄] at hE
  change P E ≤ _ at hE
  have hE' := hcomp n hn₂ 0 k a hder
  simp only [zero_add] at hE'
  change P E' ≤ _ at hE'
  have hsub : {ω | g + B * U < powEndpointTime n ω k a} ⊆ E ∪ E' := by
    intro ω hw
    by_contra ht
    have hh : |(passageTime ω (vtx 0 k) (vtx n a) : ℝ) - g| ≤ r ^ (4 / 5 : ℝ) :=
      le_of_not_gt (fun h => ht (Or.inl h))
    have hh' : stripTime 0 n ω (vtx 0 k) (vtx n a) ≤
      (passageTime ω (vtx 0 k) (vtx n a) : ℝ≥0∞) + ENNReal.ofReal L :=
      le_of_not_gt (fun h => ht (Or.inr h))
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hh'
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal hL₀] at hreal
    change powEndpointTime n ω k a ≤ _ at hreal
    change g + B * U < _ at hw
    have hscale : r ^ (4 / 5 : ℝ) = K ^ (4 / 5 : ℝ) * U :=
      Real.mul_rpow (by change 0 ≤ T + 1; positivity) hn₀.le
    have hbudget : r ^ (4 / 5 : ℝ) + A * U ≤ B * U := by
      rw [hscale]
      dsimp only [B]
      nlinarith only [Real.rpow_nonneg hn₀.le (4 / 5 : ℝ),
        mul_nonneg hQ.le (Real.rpow_nonneg hn₀.le (4 / 5 : ℝ))]
    linarith only [hreal, hw, (abs_le.mp hh).2, hL, hbudget]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    (hE.trans (ENNReal.ofReal_le_ofReal (hS r ((le_max_right R S).trans (hRS.trans hrn)))))
    hE').trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : (n : ℝ) ^ (- (2 : ℝ)) = (n : ℝ)⁻¹ ^ (2 : ℕ) := by
    rw [Real.rpow_neg hn₀.le, Real.rpow_ofNat, inv_pow]
  rw [he]
  have hi : (n : ℝ)⁻¹ ^ (2 : ℕ) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hn₁)
  have hh : (r ^ (2 : ℕ))⁻¹ ^ (2 : ℕ) ≤ (n : ℝ)⁻¹ ^ (2 : ℕ) := by
    refine (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hn₀.le hrn 2)) 2).trans ?_
    rw [← inv_pow, pow_succ _ 1, pow_one]
    exact mul_le_of_le_one_left (by positivity) hi
  dsimp only [B]
  nlinarith only [hh, hA, mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ T + 1) (4 / 5 : ℝ))
    (sq_nonneg ((n : ℝ)⁻¹)), mul_nonneg hA.le (sq_nonneg ((n : ℝ)⁻¹)), sq_nonneg ((n : ℝ)⁻¹)]

/-- The probability error for an optimizing start on the prescribed side, uniform in the heights
and tilts with a fixed vertical margin. -/
theorem same_measure_wrong_start_of_inputs
    (h_measure_stripTime_gt_passageTime_add_le_of_useful :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1))
          [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
          μ)
          (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
            |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
              P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
                    ENNReal.ofReal (C * Real.log n ^ C) <
                  stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
                ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ lam₀ B : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ 0 < B ∧
      ∀ᶠ n : ℕ in atTop, ∀ (a j : ℤ) (p lam σ : ℝ),
      |p| ≤ μ.val (pt2 0 1) - 4 * κ → (Real.log n) ^ (-4 : ℝ) ≤ lam →
      lam ≤ lam₀ → (σ = 1 ∨ σ = -1) →
      |deriv (slopeCost μ) (((a : ℝ) - j) / n) - p| ≤ lam / 6 →
      let q := p - σ * lam / 2
      P {ω | ¬ ∃ k : ℤ, 0 < σ * ((k : ℝ) - j) ∧
        powLinearCost n q a ω = ((powEndpointTime n ω k a + q * ((k : ℝ) - a) : ℝ) : EReal)} ≤
        ENNReal.ofReal (B * (n : ℝ)⁻¹ ^ (2 : ℕ)) := by
  obtain ⟨B₀, hB₀, hlow⟩ := pow_endpoint_uniform_lower F hU.exp_moment hU.assumptionW.2 P hP μ hμ
  obtain ⟨T, hT, hslope⟩ := exists_deriv_slopeCost_eq_bounded μ
    (by norm_num) hC1 (timeConstant_refl F P hP μ hμ) κ hκ
  obtain ⟨B₁, hB₁, hupp⟩ := same_strip_upper h_measure_stripTime_gt_passageTime_add_le_of_useful
    F hU P hP μ hμ κ hκ (T + 2) (by positivity)
  obtain ⟨hd, H, hH, hHolder⟩ := pow_slopeCost_deriv_holder μ hC1
  obtain ⟨c, hc, hc₁, hshape⟩ := pow_endpoint_tilt_competitor μ hd hH hHolder
  obtain ⟨R, _, hside⟩ := same_attained_on_side μ hκ hB₁.le (T + 2) (by positivity)
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  let M := (1 + (R : ℝ)) ^ (4 / 5 : ℝ) + B₁
  let K := M + 2 * V
  have hK : 0 < K := by dsimp [K, M]; positivity
  have hcut : ∀ᶠ r : ℝ in atTop, r ^ (-1 / 5 : ℝ) ≤ κ :=
    by simpa only [neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually (eventually_le_nhds hκ)
  obtain ⟨S, hS⟩ := eventually_atTop.mp hcut
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  let lam₀ := min (min κ (1 / 2)) (κ / (4 * H))
  have hlam₀pos : 0 < lam₀ := lt_min (lt_min hκ (by norm_num)) (by positivity)
  have hinv := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn
  have hnear := hinv.eventually (eventually_le_nhds (show 0 < κ / (4 * H) by positivity))
  refine ⟨lam₀, B₀ + B₁, hlam₀pos, (min_le_left _ _).trans (min_le_left _ _),
    add_pos_of_nonneg_of_pos hB₀ hB₁, ?_⟩
  filter_upwards [eventually_ge_atTop (8 : ℕ), hn.eventually_ge_atTop S,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
    hlow, hupp, pow_endpoint_eventually_advantage hc hK, hnear] with n hn₈ hnS hlog hlo hhi hbudget
    hnnear
  intro a j p lam σ hp hlam hlam₁' hσ hdp
  have hlam₁ : lam ≤ min κ (1 / 2) := hlam₁'.trans (min_le_left _ _)
  have hlamH := (le_div_iff₀ (show 0 < 4 * H by positivity)).mp (hlam₁'.trans (min_le_right _ _))
  let q := p - σ * lam / 2
  let s := ((a : ℝ) - j) / n
  let v := s - σ * c * lam ^ (4 : ℕ)
  let Δ := (n : ℝ) * c * lam ^ (5 : ℕ) / 4 - 2 * V
  have hn₈' : (8 : ℝ) ≤ n := by exact_mod_cast hn₈
  have hn₀ : (0 : ℝ) < n := by linarith only [hn₈']
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn₈']
  have hlam₀ : 0 < lam := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _).trans_le hlam
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hq : |q| ≤ V - 3 * κ := by
    have ht := abs_sub p (σ * lam / 2)
    rw [abs_div, abs_mul, hσabs, abs_of_pos hlam₀,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul] at ht
    dsimp only [q, V]
    linarith only [ht, hp, hlam₁.trans (min_le_left _ _), hκ]
  have hds : |deriv (slopeCost μ) s| ≤ V - 3 * κ := by
    have hh := abs_sub_le (deriv (slopeCost μ) s) p 0
    rw [sub_zero, sub_zero] at hh
    change |deriv (slopeCost μ) s - p| ≤ lam / 6 at hdp
    change |p| ≤ V - 4 * κ at hp
    linarith only [hh, hp, hdp, hκ, hlam₁.trans (min_le_left _ _)]
  have hs : |s| ≤ T := (hslope _ (hds.trans (by linarith only [hκ]))).2 _ rfl
  have hvs : |v - s| ≤ lam ^ (4 : ℕ) := by
    dsimp [v]
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, hσabs, one_mul, abs_of_pos hc,
      abs_of_nonneg (pow_nonneg hlam₀.le _)]
    exact mul_le_of_le_one_left (by positivity) hc₁
  obtain ⟨k₀, hx, hround⟩ := same_round_tilt μ hn₀ a (hq.trans (by linarith only [hκ]))
  let x := ((a : ℝ) - k₀) / n
  change |x - v| ≤ 1 / n at hx
  have hdv : |deriv (slopeCost μ) v - deriv (slopeCost μ) s| ≤ κ / 4 := by
    have hh := (hHolder v s).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hvs (by norm_num)) hH.le)
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (n := 4) hlam₀.le (by decide)] at hh
    nlinarith only [hh, hlamH]
  have hdx : |deriv (slopeCost μ) x - deriv (slopeCost μ) v| ≤ κ / 4 := by
    have hh := (hHolder x v).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hx (by norm_num)) hH.le)
    have hpow : (1 / (n : ℝ)) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [one_div, Real.inv_rpow hn₀.le, Real.rpow_neg hn₀.le]
    rw [hpow] at hh
    have hnear' : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ κ / (4 * H) := hnnear
    have h := (le_div_iff₀ (show 0 < 4 * H by positivity)).mp hnear'
    nlinarith only [hh, h]
  have hkder : |deriv (slopeCost μ) x| ≤ V - κ := by
    have hh := abs_sub_le (deriv (slopeCost μ) x) (deriv (slopeCost μ) v) 0
    have hh' := abs_sub_le (deriv (slopeCost μ) v) (deriv (slopeCost μ) s) 0
    rw [sub_zero, sub_zero] at hh hh'
    linarith only [hh, hh', hdx, hdv, hds, hκ]
  have hk₀ : |(a : ℝ) - k₀| ≤ (T + 2) * n := by
    have hh := abs_sub_le x v 0
    have hh' := abs_sub_le v s 0
    rw [sub_zero, sub_zero] at hh hh'
    have h₁ := (div_le_iff₀ hn₀).mpr (show (1 : ℝ) ≤ 1 * n by simpa using hn₁)
    have h₂ : lam ^ (4 : ℕ) ≤ 1 := pow_le_one₀ hlam₀.le
      (hlam₁.trans ((min_le_right _ _).trans (by norm_num)))
    have h : |x| ≤ T + 2 := by linarith only [hh, hh', hx, hvs, hs, h₁, h₂]
    dsimp [x] at h
    rwa [abs_div, abs_of_pos hn₀, div_le_iff₀ hn₀] at h
  have hcut' (r : ℝ) (hr : (n : ℝ) ≤ r) : r ^ (4 / 5 : ℝ) ≤ κ * r := by
    have hr₀ := hn₀.trans_le hr
    have ht := mul_le_mul_of_nonneg_right (hS r (hnS.trans hr)) hr₀.le
    rw [← Real.rpow_add_one hr₀.ne'] at ht
    simpa only [show (-1 / 5 : ℝ) + 1 = 4 / 5 by norm_num] using ht
  have hΔ : M * (n : ℝ) ^ (4 / 5 : ℝ) < Δ := by
    have he := mul_le_mul_of_nonneg_left (Real.one_le_rpow hn₁ (by norm_num : (0 : ℝ) ≤ 4 / 5))
      (show 0 ≤ 2 * V by positivity)
    have hh := hbudget lam hlam
    dsimp only [K] at hh
    dsimp only [Δ]
    nlinarith only [hh, he]
  have hgap (k : ℤ) (hk : 0 ≤ σ * ((j : ℝ) - k)) :
      n * slopeCost μ (((a : ℝ) - k₀) / n) + q * ((k₀ : ℝ) - a) + Δ ≤
        n * slopeCost μ (((a : ℝ) - k) / n) + q * ((k : ℝ) - a) := by
    let x := ((a : ℝ) - k) / n
    have hx : 0 ≤ σ * (x - s) := by
      have hh : σ * (x - s) = σ * ((j : ℝ) - k) / n := by
        dsimp [x, s]
        ring
      rw [hh]
      exact div_nonneg hk hn₀.le
    have hsh := hshape hlam₀ hσ hdp x hx
    change slopeCost μ v - q * v + c * lam ^ (5 : ℕ) / 4 ≤ slopeCost μ x - q * x at hsh
    have hh := mul_le_mul_of_nonneg_left hsh hn₀.le
    have he : (n : ℝ) * (slopeCost μ x - q * x) =
        n * slopeCost μ x + q * ((k : ℝ) - a) := by dsimp [x]; field_simp; ring
    rw [he] at hh
    change _ ≤ n * slopeCost μ x + _
    dsimp only [Δ]
    linarith only [hround, show (n : ℝ) * (slopeCost μ v - q * v + c * lam ^ (5 : ℕ) / 4) =
      n * (slopeCost μ v - q * v) + n * c * lam ^ (5 : ℕ) / 4 by ring, hh]
  let L := {ω | ∃ k : ℤ, powEndpointTime n ω k a <
    n * slopeCost μ (((a : ℝ) - k) / n) - (n + |(a : ℝ) - k|) ^ (4 / 5 : ℝ)}
  let U := {ω | n * slopeCost μ (((a : ℝ) - k₀) / n) + B₁ * (n : ℝ) ^ (4 / 5 : ℝ) <
    powEndpointTime n ω k₀ a}
  have hsub : {ω | ¬ ∃ k : ℤ, 0 < σ * ((k : ℝ) - j) ∧ powLinearCost n q a ω =
        ((powEndpointTime n ω k a + q * ((k : ℝ) - a) : ℝ) : EReal)} ⊆ L ∪ U := by
    intro ω hw
    by_contra hb
    exact hw (hside hn₈ ω a j k₀ hq hk₀ hcut' (fun k => le_of_not_gt (fun h => hb (Or.inl ⟨k, h⟩)))
      (le_of_not_gt (fun h => hb (Or.inr h))) hgap hΔ)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (hlo.2 a) (hhi.2 k₀ a hk₀ hkder)).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end FPPCurvature
