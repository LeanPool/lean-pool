/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ToomreDiskInterface.Attainment

/-! # Toomre disk interface: regimes

Zero width recovers the sharp disk, width equal
to sharp dispersion halves the peak wavenumber
and doubles the squared Toomre parameter. The
critical dispersion gives the marginal boundary.
Width realizes that dispersion when its gap from
sharp dispersion squared is a rational square.
Large widths bound all three readouts. Length and
velocity rescaling preserve the squared Toomre parameter.
-/

namespace LeanPool.ToomreDiskInterface

public section

theorem dispSq_zero_width (v : Rat) :
    dispSq v 0 = v * v := by
  unfold dispSq; grind

theorem dispSq_width_eq_disp (v : Rat) :
    dispSq v v = 2 * (v * v) := by
  unfold dispSq; grind

theorem peak_width_eq_disp {B v : Rat}
    (hv : v ≠ 0) :
    peakK B (dispSq v v)
      = peakK B (v * v) / 2 := by
  unfold peakK dispSq
  grind

theorem qSq_width_eq_disp {K B v : Rat}
    (_hB : B ≠ 0) :
    qSq K B (dispSq v v)
      = 2 * qSq K B (v * v) := by
  unfold qSq dispSq
  grind

theorem min_width_eq_disp {K B v : Rat}
    (_hv : v ≠ 0) :
    minOmegaSq K B (dispSq v v)
      = K - B * B / (8 * (v * v)) := by
  unfold minOmegaSq dispSq
  grind

theorem marginal_regime {K B : Rat}
    (hK : 0 < K) (hB : 0 < B) :
    qSq K B (critDispSq K B) = 1
      ∧ minOmegaSq K B (critDispSq K B) = 0
      ∧ omegaSq K B (critDispSq K B)
          (peakK B (critDispSq K B)) = 0
      ∧ ∀ k : Rat, 0 ≤ k →
          0 ≤ omegaSq K B (critDispSq K B) k := by
  have hD : 0 < critDispSq K B := critDispSq_pos hK hB
  have hBB : B * B ≠ 0 := by
    have hp := sq_pos_of_ne (show B ≠ 0 by grind)
    grind
  have hq : qSq K B (critDispSq K B) = 1 := by
    unfold qSq critDispSq
    grind
  have hmin : minOmegaSq K B (critDispSq K B) = 0 := by
    unfold minOmegaSq critDispSq
    grind
  refine ⟨hq, hmin, ?_, ?_⟩
  · rw [omegaSq_peak (by grind : critDispSq K B ≠ 0)]
    exact hmin
  · exact (stable_all_iff hK hB hD).mpr (by grind)

theorem large_width_peak_bound {B v sigma : Rat}
    (hB : 0 < B) (hs : sigma ≠ 0) :
    peakK B (dispSq v sigma)
      ≤ B / (2 * (sigma * sigma)) := by
  have hss : 0 < sigma * sigma := sq_pos_of_ne hs
  have hD : 0 < dispSq v sigma := by
    unfold dispSq
    have hv := sq_nonneg v
    grind
  unfold peakK dispSq
  have hv := sq_nonneg v
  rw [div_le_div_of_pos
    (show (0:Rat) < 2 * (v * v + sigma * sigma) by grind)
    (show (0:Rat) < 2 * (sigma * sigma) by grind)]
  have h := Rat.mul_le_mul_of_nonneg_left
    (show 2 * (sigma * sigma)
      ≤ 2 * (v * v + sigma * sigma) by grind)
    (show (0:Rat) ≤ B by grind)
  grind

theorem large_width_min_bound {K B v sigma : Rat}
    (_hB : 0 < B) (hs : sigma ≠ 0) :
    K - B * B / (4 * (sigma * sigma))
      ≤ minOmegaSq K B (dispSq v sigma) := by
  have hss : 0 < sigma * sigma := sq_pos_of_ne hs
  have hD : 0 < dispSq v sigma := by
    unfold dispSq
    have hv := sq_nonneg v
    grind
  unfold minOmegaSq dispSq
  have hfrac : B * B / (4 * (v * v + sigma * sigma))
      ≤ B * B / (4 * (sigma * sigma)) := by
    have hv := sq_nonneg v
    rw [div_le_div_of_pos
      (show (0:Rat) < 4 * (v * v + sigma * sigma) by grind)
      (show (0:Rat) < 4 * (sigma * sigma) by grind)]
    have hBB := sq_nonneg B
    have h := Rat.mul_le_mul_of_nonneg_left
      (show 4 * (sigma * sigma)
        ≤ 4 * (v * v + sigma * sigma) by grind)
      hBB
    grind
  grind

theorem large_width_qSq_bound {K B v sigma : Rat}
    (hK : 0 < K) (hB : 0 < B) :
    4 * K * (sigma * sigma) / (B * B)
      ≤ qSq K B (dispSq v sigma) := by
  unfold qSq dispSq
  rw [div_le_div_of_pos
    (sq_pos_of_ne (by grind : B ≠ 0))
    (sq_pos_of_ne (by grind : B ≠ 0))]
  have hv := sq_nonneg v
  have hBB := sq_nonneg B
  have h := Rat.mul_le_mul_of_nonneg_left
    (show 4 * K * (sigma * sigma)
      ≤ 4 * K * (v * v + sigma * sigma) by
      have hKv : 0 ≤ 4 * K * (v * v) :=
        Rat.mul_nonneg (by grind) hv
      grind)
    hBB
  grind

theorem length_scaling_omega {K B D k lam : Rat}
    (hlam : lam ≠ 0) :
    omegaSq (K / (lam * lam)) (B / lam) D (k / lam)
      = omegaSq K B D k / (lam * lam) := by
  unfold omegaSq
  grind

theorem length_scaling_peak {B D lam : Rat}
    (_hlam : lam ≠ 0) :
    peakK (B / lam) D = peakK B D / lam := by
  unfold peakK
  grind

theorem length_scaling_min {K B D lam : Rat}
    (_hlam : lam ≠ 0) :
    minOmegaSq (K / (lam * lam)) (B / lam) D
      = minOmegaSq K B D / (lam * lam) := by
  unfold minOmegaSq
  grind

theorem length_scaling_qSq {K B D lam : Rat}
    (_hlam : lam ≠ 0) (hB : B ≠ 0) :
    qSq (K / (lam * lam)) (B / lam) D
      = qSq K B D := by
  unfold qSq
  grind

theorem velocity_scaling_omega {K B D k s : Rat} :
    omegaSq (s * s * K) (s * s * B) (s * s * D) k
      = s * s * omegaSq K B D k := by
  unfold omegaSq
  grind

theorem velocity_scaling_peak {B D s : Rat}
    (hs : s ≠ 0) (hD : D ≠ 0) :
    peakK (s * s * B) (s * s * D) = peakK B D := by
  unfold peakK
  grind

theorem velocity_scaling_min {K B D s : Rat}
    (hs : s ≠ 0) (hD : D ≠ 0) :
    minOmegaSq (s * s * K) (s * s * B) (s * s * D)
      = s * s * minOmegaSq K B D := by
  unfold minOmegaSq
  grind

theorem velocity_scaling_qSq {K B D s : Rat}
    (hs : s ≠ 0) (hB : B ≠ 0) :
    qSq (s * s * K) (s * s * B) (s * s * D)
      = qSq K B D := by
  unfold qSq
  grind

theorem qSq_invariant_iff {K1 B1 D1 K2 B2 D2 : Rat}
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) :
    qSq K1 B1 D1 = qSq K2 B2 D2
      ↔ K1 * D1 * (B2 * B2)
        = K2 * D2 * (B1 * B1) := by
  unfold qSq
  constructor
  · intro h
    have hmul := congrArg
      (fun x => x * ((B1 * B1) * (B2 * B2))) h
    grind
  · intro h
    grind

/-! ## Regimes mains -/

/-- Main: disk_regimes. -/
theorem disk_regimes
    {K B v sigma : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hv : 0 < v)
    (hs : sigma ≠ 0)
    :
    dispSq v 0 = v * v
      ∧ dispSq v v = 2 * (v * v)
      ∧ peakK B (dispSq v v)
          = peakK B (v * v) / 2
      ∧ qSq K B (dispSq v v)
          = 2 * qSq K B (v * v)
      ∧ minOmegaSq K B (dispSq v v)
          = K - B * B / (8 * (v * v))
      ∧ qSq K B (critDispSq K B) = 1
      ∧ minOmegaSq K B (critDispSq K B) = 0
      ∧ peakK B (dispSq v sigma)
          ≤ B / (2 * (sigma * sigma))
      ∧ K - B * B / (4 * (sigma * sigma))
          ≤ minOmegaSq K B (dispSq v sigma)
      ∧ 4 * K * (sigma * sigma) / (B * B)
          ≤ qSq K B (dispSq v sigma) := by
  have hmarg := marginal_regime hK hB
  exact ⟨dispSq_zero_width v,
    dispSq_width_eq_disp v,
    peak_width_eq_disp (by grind),
    qSq_width_eq_disp (by grind),
    min_width_eq_disp (by grind),
    hmarg.1, hmarg.2.1,
    large_width_peak_bound hB hs,
    large_width_min_bound hB hs,
    large_width_qSq_bound hK hB⟩

/-- Main: scaling_regimes. -/
theorem scaling_regimes
    {K B D k lam s : Rat}
    (hB : 0 < B)
    (hD : 0 < D)
    (hlam : lam ≠ 0)
    (hs : s ≠ 0)
    :
    omegaSq (K / (lam * lam)) (B / lam) D (k / lam)
        = omegaSq K B D k / (lam * lam)
      ∧ peakK (B / lam) D = peakK B D / lam
      ∧ minOmegaSq (K / (lam * lam)) (B / lam) D
          = minOmegaSq K B D / (lam * lam)
      ∧ qSq (K / (lam * lam)) (B / lam) D
          = qSq K B D
      ∧ omegaSq (s * s * K) (s * s * B)
            (s * s * D) k
          = s * s * omegaSq K B D k
      ∧ peakK (s * s * B) (s * s * D) = peakK B D
      ∧ minOmegaSq (s * s * K) (s * s * B)
            (s * s * D)
          = s * s * minOmegaSq K B D
      ∧ qSq (s * s * K) (s * s * B) (s * s * D)
          = qSq K B D := by
  exact ⟨length_scaling_omega hlam,
    length_scaling_peak hlam,
    length_scaling_min hlam,
    length_scaling_qSq hlam (by grind),
    velocity_scaling_omega,
    velocity_scaling_peak hs (by grind),
    velocity_scaling_min hs (by grind),
    velocity_scaling_qSq hs (by grind)⟩
