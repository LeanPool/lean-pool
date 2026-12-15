/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Charges
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Linarith

/-! The gap displacement estimates at tube switches and at intermediate vertices. -/

public section

namespace FPPCurvature.TubeSetup

open CurvatureVariance FPPLattice SimpleGraph

variable {T : TubeSetup} {η M : ℝ}

theorem runs_time_span (h : T.Fits) (hα : T.α ≤ 1) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T.K)
    {x y : Vertex 1}
    (hx : T.cut a * T.L ≤ x.1 ∧ x.1 ≤ T.cut b * T.L)
    (hy : T.cut a * T.L ≤ y.1 ∧ y.1 ≤ T.cut b * T.L) :
    T.time x ∈ Set.Icc (0 : ℝ) T.α ∧ T.time y ∈ Set.Icc (0 : ℝ) T.α ∧
      |T.time y - T.time x| ≤ ((b - a : ℕ) : ℝ) / T.K := by
  have ha := T.tubes_cut_mono (Nat.zero_le a)
  have hk := T.tubes_cut_mono hb
  have hl : 0 ≤ (T.L : ℤ) := Int.natCast_nonneg _
  have hx' := tubes_globalTime_mem h ((mul_le_mul_of_nonneg_right ha hl).trans hx.1)
    (hx.2.trans (mul_le_mul_of_nonneg_right hk hl))
  have hy' := tubes_globalTime_mem h ((mul_le_mul_of_nonneg_right ha hl).trans hy.1)
    (hy.2.trans (mul_le_mul_of_nonneg_right hk hl))
  have hsx := T.runs_time_between_cuts h.K_pos h.r_pos h.length_eq hx
  have hsy := T.runs_time_between_cuts h.K_pos h.r_pos h.length_eq hy
  have hKr : (0 : ℝ) < T.K := Nat.cast_pos.mpr h.K_pos
  refine ⟨hx', hy', ?_⟩
  have hlen : (b : ℝ) * T.α / T.K - (a : ℝ) * T.α / T.K ≤ ((b - a : ℕ) : ℝ) / T.K := by
    rw [← sub_div, ← sub_mul, Nat.cast_sub hab]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.cast_le.mpr hab)) hα) hKr.le
  rw [abs_le]
  exact ⟨by linarith only [hsx.2, hsy.1, hlen], by linarith only [hsy.2, hsx.1, hlen]⟩

theorem runs_short_variation (h : T.Fits) (hs : T.RunScales η M)
    {n : ℕ} (hspan : T.shortSpan n) {x y : Vertex 1}
    (hx : T.time x ∈ Set.Icc (0 : ℝ) T.α)
    (hy : T.time y ∈ Set.Icc (0 : ℝ) T.α)
    (ht : |T.time y - T.time x| ≤ (n : ℝ) / T.K) :
    |T.f (T.time y) - T.f (T.time x)| ≤ η := by
  have hl := lipschitzOnWith_iff_dist_le_mul.mp h.curve_lip _ hy _ hx
  simp only [Real.dist_eq, Real.coe_toNNReal _ h.D_nonneg] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left ht h.D_nonneg).trans (hs.short_time n hspan))

theorem runs_gap_nonneg_part (T : TubeSetup)
    (hold : ChannelOldTests T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K
      T.D T.c₁ T.PK T.w T.R T.Qs T.Qm T.W T.ω)
    (hs : T.RunScales η M) (hc₁ : 0 < T.c₁)
    {a b : ℕ} (hab : a < b) (hb : b ≤ T.K)
    {u v : Vertex 1} (q : ChannelWalk u v)
    (hq : IsLayeredWalk T.L (T.cut a) (T.cut b) q)
    (hbounded : |T.height u| ≤ T.D + 1 ∨ |T.height v| ≤ T.D + 1) :
    -T.PK * T.gapScale (b - a) ≤ T.scaledCost T.ω q := by
  have hn : 1 ≤ b - a := by omega
  have hK : b - a ≤ T.K := by omega
  have hc := T.runs_old_scaled hold hs.Q_pos hab hb (hs.gap_pos _ hn hK) q hq hbounded
  have hnon := div_nonneg (mul_nonneg hc₁.le (abs_nonneg (T.height v - T.height u)))
    (T.runs_gapScale_pos hs hn hK).le
  linarith only [hc, hnon]

theorem runs_old_split_displacement (T : TubeSetup)
    (hold : ChannelOldTests T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K
      T.D T.c₁ T.PK T.w T.R T.Qs T.Qm T.W T.ω)
    (hs : T.RunScales η M) (hc₁ : 0 < T.c₁)
    {a b : ℕ} (hab : a < b) (hb : b ≤ T.K)
    {u v : Vertex 1} (q : ChannelWalk u v) (hq : IsLayeredWalk T.L (T.cut a) (T.cut b) q)
    (hu : |T.height u| ≤ T.D + 1) (hv : |T.height v| ≤ T.D + 1)
    {z : Vertex 1} (hz : z ∈ q.support) :
    T.c₁ * |T.height z - T.height u| / T.gapScale (b - a) -
      2 * T.PK * T.gapScale (b - a) ≤ T.scaledCost T.ω q ∧
    T.c₁ * |T.height z - T.height v| / T.gapScale (b - a) -
      2 * T.PK * T.gapScale (b - a) ≤ T.scaledCost T.ω q := by
  have hn : 1 ≤ b - a := by omega
  have hK : b - a ≤ T.K := by omega
  have hL := T.runs_old_scaled hold hs.Q_pos hab hb (hs.gap_pos _ hn hK)
    (q.takeUntil z hz) (hq.takeUntil hz) (Or.inl hu)
  have hR := T.runs_old_scaled hold hs.Q_pos hab hb (hs.gap_pos _ hn hK)
    (q.dropUntil z hz) (hq.dropUntil hz) (Or.inr hv)
  have hl := T.runs_gap_nonneg_part hold hs hc₁ hab hb (q.takeUntil z hz) (hq.takeUntil hz) (Or.inl
    hu)
  have hr := T.runs_gap_nonneg_part hold hs hc₁ hab hb (q.dropUntil z hz) (hq.dropUntil hz) (Or.inr
    hv)
  have hsum : T.scaledCost T.ω q =
      T.scaledCost T.ω (q.takeUntil z hz) + T.scaledCost T.ω (q.dropUntil z hz) := by
    unfold scaledCost
    rw [← add_div, ← tubes_cost_append, Walk.take_spec]
  rw [abs_sub_comm (T.height z) (T.height v)]
  constructor
  · linarith only [hL, hr, hsum]
  · linarith only [hR, hl, hsum]

/-- Every vertex of a short gap is close to its box endpoint. The whole-gap bound first bounds the
remote endpoint, so it can then be used in the estimate for an arbitrary cut of the gap. -/
theorem runs_motion_all (T : TubeSetup)
    (hold : ChannelOldTests T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K
      T.D T.c₁ T.PK T.w T.R T.Qs T.Qm T.W T.ω)
    (hs : T.RunScales η M) (hc₁ : 0 < T.c₁)
    {a b : ℕ} (hab : a < b) (hb : b ≤ T.K) (hspan : T.shortSpan (b - a))
    {u v : Vertex 1} (q : ChannelWalk u v) (hq : IsLayeredWalk T.L (T.cut a) (T.cut b) q)
    {B ξ : ℝ} (hB : T.scaledCost T.ω q ≤ B) (hη : 0 < η) (hBη : 0 ≤ B + η)
    (hξ : (B + 2 * η) * η ≤ T.c₁ * ξ) (hsmall : η + ξ ≤ 1)
    {z : Vertex 1} (hz : z ∈ q.support) :
    (|T.height u| ≤ T.D + η → |T.height z - T.height u| ≤ ξ) ∧
    (|T.height v| ≤ T.D + η → |T.height z - T.height v| ≤ ξ) := by
  have hn : 1 ≤ b - a := by omega
  have hK : b - a ≤ T.K := by omega
  have hqpos := T.runs_gapScale_pos hs hn hK
  have hqle := T.runs_short_gapScale_le hs hn hK hspan
  have hp := hs.short_error _ hn hK hspan
  have hξ' : (B + η) * η ≤ T.c₁ * ξ := (mul_le_mul_of_nonneg_right (by linarith only [hη])
  hη.le).trans hξ
  have hremote (hbound : |T.height u| ≤ T.D + 1 ∨ |T.height v| ≤ T.D + 1) :
      |T.height v - T.height u| ≤ ξ := by
    have hc := T.runs_old_scaled hold hs.Q_pos hab hb (hs.gap_pos _ hn hK) q hq hbound
    exact le_of_mul_le_mul_left ((T.runs_short_motion hs hn hK hspan hc hB hBη).trans hξ') hc₁
  have hcut (hu : |T.height u| ≤ T.D + 1) (hv : |T.height v| ≤ T.D + 1) :
      |T.height z - T.height u| ≤ ξ ∧ |T.height z - T.height v| ≤ ξ := by
    obtain ⟨hl, hr⟩ := T.runs_old_split_displacement hold hs hc₁ hab hb q hq hu hv hz
    have hfinish {d : ℝ} (hd : T.c₁ * d / T.gapScale (b - a) - 2 * T.PK * T.gapScale (b - a) ≤
        T.scaledCost T.ω q) : d ≤ ξ := by
      have hh := (div_le_iff₀ hqpos).mp (show T.c₁ * d / T.gapScale (b - a) ≤ B + 2 * η by
        linarith only [hd, hB, hp])
      have hmul := mul_le_mul_of_nonneg_left hqle (by linarith only [hBη, hη] : 0 ≤ B + 2 * η)
      exact le_of_mul_le_mul_left (hh.trans (hmul.trans hξ)) hc₁
    exact ⟨hfinish hl, hfinish hr⟩
  have hξ₀ : 0 ≤ ξ := nonneg_of_mul_nonneg_right ((mul_nonneg hBη hη.le).trans hξ') hc₁
  refine ⟨fun hu => ?_, fun hv => ?_⟩
  · have hu' : |T.height u| ≤ T.D + 1 := by linarith only [hu, hsmall, hξ₀]
    have hv' : |T.height v| ≤ T.D + 1 := by
      linarith only [hu, hsmall, hremote (Or.inl hu'), abs_sub_abs_le_abs_sub (T.height v) (T.height
      u)]
    exact (hcut hu' hv').1
  · have hv' : |T.height v| ≤ T.D + 1 := by linarith only [hv, hsmall, hξ₀]
    have hu' : |T.height u| ≤ T.D + 1 := by
      have hh := hremote (Or.inr hv')
      rw [abs_sub_comm] at hh
      linarith only [hv, hsmall, hh, abs_sub_abs_le_abs_sub (T.height u) (T.height v)]
    exact (hcut hu' hv').2

end FPPCurvature.TubeSetup
