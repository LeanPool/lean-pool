/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Geometry
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.Directions
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.TreeGeometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.RadialHits
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.Cones
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Direction control from Euclidean excess at dyadic scales -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric Filter
open IsotropicVariance.Paper.Proofs.SlabComparison

namespace FPPFluctuations.Direction

/-- Every radius above the lower cutoff belongs to a dyadic annulus. -/
theorem direction_exists_dyadic_scale {R r : ℝ} (hR : 0 < R) (hr : R ≤ r) :
    ∃ k : ℕ, R * 2 ^ k ≤ r ∧ r < 2 * (R * 2 ^ k) := by
  have hex : ∃ n : ℕ, r < R * 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / R) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, (div_lt_iff₀ hR).mp hn |>.trans_eq (mul_comm _ _)⟩
  generalize he : Nat.find hex = n
  have hn := Nat.find_spec hex
  rw [he] at hn
  cases n with
  | zero => simp only [pow_zero, mul_one] at hn; exact (hn.not_ge hr).elim
  | succ k =>
    have hk : k < Nat.find hex := by rw [he]; exact Nat.lt_succ_self k
    refine ⟨k, le_of_not_gt (Nat.find_min hex hk), hn.trans_eq ?_⟩
    rw [pow_succ]
    ring

private theorem direction_step_bound {z x y : Pt 1} {s D : ℝ} (hs : 0 < s) (hD : 0 ≤ D)
    (hx : s ≤ dist x z) (hy : 0 < dist y z)
    (h : dist x z + dist x y - dist y z ≤ D * s ^ ((24 : ℝ) / 25)) :
    ‖direction (x - z) - direction (y - z)‖ ≤
      Real.sqrt (2 * D) * s ^ (-(1 : ℝ) / 50) := by
  have hx' : x ≠ z := dist_pos.mp (hs.trans_le hx)
  have hy' : y ≠ z := dist_pos.mp hy
  have hdir := direction_change_sq_le (sub_ne_zero.mpr hx') (sub_ne_zero.mpr hy')
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm (a := y) (b := x), dist_comm y x, ← dist_eq_norm (a
    := x) (b := z),
    ← dist_eq_norm (a := y) (b := z)] at hdir
  have hsquare : ‖direction (x - z) - direction (y - z)‖ ^ 2 * s ≤
      2 * (D * s ^ ((24 : ℝ) / 25)) :=
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans (hdir.trans (mul_le_mul_of_nonneg_left h (by
      norm_num)))
  have heq : (Real.sqrt (2 * D) * s ^ (-(1 : ℝ) / 50)) ^ 2 * s =
      2 * (D * s ^ ((24 : ℝ) / 25)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hs.le, mul_assoc,
      ← Real.rpow_add_one hs.ne']
    rw [show -(1 : ℝ) / 50 * (↑(2 : ℕ) : ℝ) + 1 = 24 / 25 by norm_num]
    ring
  rw [← heq] at hsquare
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    ((mul_le_mul_iff_of_pos_right hs).mp hsquare)

/-- Small ordered triangle excess on every dyadic annulus controls the difference of the
starting and terminal displacement directions. The endpoint must have positive radius. -/
theorem direction_close_of_dyadic_excess {D : ℝ} (hD : 0 ≤ D) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R ≥ R₁, ∀ {f : ℝ → Pt 1},
      ContinuousOn f (Icc (0 : ℝ) 1) → ∀ {z : Pt 1}, 0 < dist (f 1) z →
      (∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc t 1,
        R * 2 ^ k ≤ dist (f t) z → dist (f t) z ≤ 2 * (R * 2 ^ k) →
        dist (f u) z ≤ 2 * (R * 2 ^ k) →
        dist (f t) z + dist (f t) (f u) - dist (f u) z ≤
          D * (R * 2 ^ k) ^ ((24 : ℝ) / 25)) →
      ∀ t ∈ Icc (0 : ℝ) 1, R ≤ dist (f t) z →
        ‖direction (f t - z) - direction (f 1 - z)‖ ≤ 1 / 4 := by
  let q := (2 : ℝ) ^ (-(1 : ℝ) / 50)
  let A := Real.sqrt (2 * D) / (1 - q)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hA : 0 ≤ A := div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hq).le
  have hlim : Tendsto (fun r : ℝ => A * r ^ (-(1 : ℝ) / 50)) atTop (nhds 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 50 by norm_num)).const_mul A
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_le_nhds (by norm_num : (0 :
  ℝ) < 1 / 4)))
  refine ⟨max 1 r₀, le_max_left _ _, ?_⟩
  intro R hR f hf z hz hexcess
  have hRpos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  let s (k : ℕ) := R * (2 : ℝ) ^ k
  let G (k : ℕ) := A * s k ^ (-(1 : ℝ) / 50)
  have hs (k : ℕ) : 0 < s k := by dsimp [s]; positivity
  have hsnext (k : ℕ) : s (k + 1) = 2 * s k := by simp only [s, pow_succ]; ring
  have hG (k : ℕ) : 0 ≤ G k := mul_nonneg hA (Real.rpow_nonneg (hs k).le _)
  have hsplit (k : ℕ) : Real.sqrt (2 * D) * s k ^ (-(1 : ℝ) / 50) + G (k + 1) = G k := by
    dsimp only [G]
    rw [hsnext, Real.mul_rpow (by norm_num) (hs k).le]
    change _ + A * (q * _) = _
    have h := (div_mul_cancel₀ (Real.sqrt (2 * D)) (sub_pos.mpr hq).ne' :
      A * (1 - q) = Real.sqrt (2 * D))
    rw [← h]
    ring
  have hstep (k : ℕ) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc t 1)
      (htl : s k ≤ dist (f t) z) (htu : dist (f t) z ≤ 2 * s k)
      (hul : 0 < dist (f u) z) (huu : dist (f u) z ≤ 2 * s k) :
      ‖direction (f t - z) - direction (f u - z)‖ ≤
        Real.sqrt (2 * D) * s k ^ (-(1 : ℝ) / 50) :=
    direction_step_bound (hs k) hD htl hul (hexcess k t ht u hu htl htu huu)
  have hchain (N : ℕ) : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      s k ≤ dist (f t) z → dist (f t) z ≤ 2 * s k →
      dist (f 1) z ≤ 2 * s (k + N) →
      ‖direction (f t - z) - direction (f 1 - z)‖ ≤ G k := by
    induction N with
    | zero =>
      intro k t ht htl htu hend
      have h := hstep k ht ⟨ht.2, le_rfl⟩ htl htu hz hend
      rw [← hsplit]
      exact h.trans (le_add_of_nonneg_right (hG _))
    | succ N ih =>
      intro k t ht htl htu hend
      by_cases h : dist (f 1) z ≤ 2 * s k
      · rw [← hsplit]
        exact (hstep k ht ⟨ht.2, le_rfl⟩ htl htu hz h).trans (le_add_of_nonneg_right (hG _))
      · have hc : ContinuousOn (fun u => dist (f u) z) (Icc t 1) :=
          fun v hv => ((hf.mono (Icc_subset_Icc_left ht.1)) v hv).dist continuousWithinAt_const
        obtain ⟨u, hu, hur⟩ := intermediate_value_Icc ht.2 hc ⟨htu, (lt_of_not_ge h).le⟩
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hu.1, hu.2⟩
        have hnext : s (k + 1) = dist (f u) z := (hsnext k).trans hur.symm
        have hupp : dist (f u) z ≤ 2 * s (k + 1) := by rw [← hnext]; linarith [hs (k + 1)]
        have hterm : dist (f 1) z ≤ 2 * s (k + 1 + N) := by
          rwa [show k + 1 + N = k + (N + 1) by omega]
        have h₁ := hstep k ht hu htl htu ((hs (k + 1)).trans_eq hnext) hur.le
        have h₂ := ih (k + 1) u hu' hnext.le hupp hterm
        rw [← hsplit]
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  intro t ht hrad
  obtain ⟨k, hk₁, hk₂⟩ := direction_exists_dyadic_scale hRpos hrad
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (dist (f 1) z / s k) (by norm_num : (1 : ℝ) < 2)
  have hend : dist (f 1) z ≤ 2 * s (k + N) := by
    have h := (div_lt_iff₀ (hs k)).mp hN
    have hkN : (2 : ℝ) ^ N * s k = s (k + N) := by simp only [s, pow_add]; ring
    rw [hkN] at h
    linarith [hs (k + N)]
  have hsR : R ≤ s k := le_mul_of_one_le_right hRpos.le (one_le_pow₀ (by norm_num))
  exact (hchain N k t ht hk₁ hk₂.le hend).trans (hr₀ _ ((le_max_right _ _).trans (hR.trans hsR)))

/-- A quarter-unit change of direction changes the normalized longitudinal coordinate by
at most a quarter, with either orientation of the longitudinal axis. -/
theorem direction_lon_cone {x z w : Pt 1} {ε : ℝ} (hx : 0 < dist x z)
    (hε : ε = 1 ∨ ε = -1)
    (hw : 3 / 4 ≤ ε * Pt.lon (direction (w - z)))
    (hclose : ‖direction (x - z) - direction (w - z)‖ ≤ 1 / 4) :
    dist x z / 2 ≤ ε * (Pt.lon x - Pt.lon z) := by
  have h := (IsotropicVariance.Paper.Proofs.Profiles.abs_lon_le_norm (direction (x - z) - direction
  (w - z))).trans hclose
  rw [Pt.lon_sub, abs_le] at h
  have hl : 1 / 2 ≤ ε * Pt.lon (direction (x - z)) := by
    rcases hε with rfl | rfl <;> linarith
  have heq := congrArg Pt.lon (norm_smul_direction (x - z))
  rw [Pt.lon_smul, Pt.lon_sub, ← dist_eq_norm] at heq
  have hm := mul_le_mul_of_nonneg_left hl hx.le
  calc
    dist x z / 2 = dist x z * (1 / 2) := by ring
    _ ≤ dist x z * (ε * Pt.lon (direction (x - z))) := hm
    _ = ε * (Pt.lon x - Pt.lon z) := by rw [← heq]; ring

end FPPFluctuations.Direction
