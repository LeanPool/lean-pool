/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Pin
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring

/-! Rounding the tilted shape competitor and excluding starts on the wrong side of it. -/

public section

namespace FPPLattice

open CurvatureVariance

private theorem pow_endpoint_tilt_price_eq (μ : PtNorm 1) {n : ℕ} (hn : 0 < (n : ℝ))
    (q : ℝ) (a k : ℤ) :
    n * (slopeCost μ (((a : ℝ) - k) / n) - q * (((a : ℝ) - k) / n)) =
      n * slopeCost μ (((a : ℝ) - k) / n) + q * ((k : ℝ) - a) := by
  field_simp
  ring

/-- The integer rounding of a slope (v) has adjusted shape cost within
twice the vertical time constant of the adjusted cost at (v). -/
theorem pow_endpoint_round_tilt (μ : PtNorm 1) {n : ℕ} (hn : 8 ≤ n)
    (a : ℤ) {q v : ℝ} (hq : |q| ≤ μ.val (pt2 0 1)) (hv : |v| ≤ 7 / 4) :
    ∃ k : ℤ, |(a : ℝ) - k| ≤ 2 * n ∧
      n * slopeCost μ (((a : ℝ) - k) / n) + q * ((k : ℝ) - a) ≤
        n * (slopeCost μ v - q * v) + 2 * μ.val (pt2 0 1) := by
  let k := a - ⌊(n : ℝ) * v⌋
  let x := ((a : ℝ) - k) / n
  let V := μ.val (pt2 0 1)
  have hn₈ : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hn₈]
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
  refine ⟨k, ?_, ?_⟩
  · have hh := abs_sub_le ((a : ℝ) - k) ((n : ℝ) * v) 0
    rw [sub_zero, sub_zero, abs_mul, abs_of_pos hn₀] at hh
    nlinarith only [hh, hx, mul_le_mul_of_nonneg_left hv hn₀.le, hn₈]
  · rw [← pow_endpoint_tilt_price_eq μ hn₀]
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
theorem pow_endpoint_attained_on_side (μ : PtNorm 1) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ {n : ℕ} (_hn : 8 ≤ n) (ω : Config 1)
      (a j k₀ : ℤ) {q σ Δ : ℝ} (_hq : |q| ≤ μ.val (pt2 0 1) - 3 * κ)
      (_hk₀ : |(a : ℝ) - k₀| ≤ 2 * n)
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
  let K := A + 4 * V + B
  let R := ⌈(K + A + κ + 1) / (2 * κ)⌉₊ + 2
  have hV : 0 ≤ V := apply_nonneg _ _
  have hA : 0 ≤ A := apply_nonneg _ _
  have hR : K + A + κ < 2 * κ * R := by
    have hh := Nat.le_ceil ((K + A + κ + 1) / (2 * κ))
    have hh' := (div_le_iff₀ (show 0 < 2 * κ by positivity)).mp hh
    dsimp only [R]
    push_cast
    nlinarith only [hh', hκ]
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
    (by dsimp [R]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ⌈(K + A + κ + 1) / (2 * κ)⌉₊])
    hn₀.le))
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

end FPPLattice
