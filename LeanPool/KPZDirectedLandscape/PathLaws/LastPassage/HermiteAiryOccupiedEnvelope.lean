/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryOutwardBound
import Mathlib.Analysis.Polynomial.Basic
/-! # Occupied Hermite edge estimates
Turning-point comparisons for the occupied-mode estimates in Adler–van Moerbeke,
Lemma 7.2 and Proposition 7.1.
-/
@[expose] public section

namespace PathLaws
open scoped Topology

/-- The turning points in `hermiteMode_outward_bound` are separated by at least
one rank gap divided by the larger square root. -/
theorem hermite_turning_point_gap (N m : ℝ) (hN : 0 < N) (hm : 0 ≤ m)
    (hmN : m ≤ N) :
    (N - m) / Real.sqrt N ≤ 2 * (Real.sqrt N - Real.sqrt m) := by
  -- Compare the two square roots and use their squares to factor the gap.
  have hrootN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hrootm : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hroots : Real.sqrt m ≤ Real.sqrt N := Real.sqrt_le_sqrt hmN
  have hsqN : (Real.sqrt N)^2 = N := Real.sq_sqrt hN.le
  have hsqm : (Real.sqrt m)^2 = m := Real.sq_sqrt hm
  apply (div_le_iff₀ hrootN).2
  nlinarith [sq_nonneg (Real.sqrt N - Real.sqrt m)]

/-- In the upper half of the occupied ranks, the sixth-root scale ratio is
bounded below and above, as required to transfer `hermiteMode_outward_bound`. -/
theorem hermite_occupied_sixth_root_ratio (N m : ℝ) (hN : 0 < N)
    (hm : N / 2 ≤ m) (hmN : m ≤ N) :
    (1 : ℝ) / 2 ≤ (m / N)^((1 : ℝ) / 6) ∧
      (m / N)^((1 : ℝ) / 6) ≤ 1 := by
  -- The rank ratio lies in the fixed interval [1/2, 1].
  have hmpos : 0 < m := by linarith
  have hrpos : 0 < m / N := div_pos hmpos hN
  have hrlo : (1 : ℝ) / 2 ≤ m / N := by
    apply (le_div_iff₀ hN).2
    linarith
  have hrhi : m / N ≤ 1 := (div_le_one hN).2 hmN
  -- A positive fractional power increases a ratio at most one.
  have hpow : m / N ≤ (m / N)^((1 : ℝ) / 6) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hrpos hrhi (by norm_num : (1 : ℝ) / 6 ≤ 1))
  exact ⟨hrlo.trans hpow, by
    simpa only [Real.one_rpow] using
      (Real.rpow_le_rpow hrpos.le hrhi (by norm_num : (0 : ℝ) ≤ 1 / 6))⟩

/-- The edge-normalization ratio is bounded uniformly on the upper half of
occupied ranks, for the normalization in `hermiteMode_outward_bound`. -/
theorem hermite_occupied_prefactor_le (N m : ℝ) (hN : 0 < N)
    (hm : N / 2 ≤ m) (hmN : m ≤ N) :
    N^((1 : ℝ) / 12) ≤ 2 * m^((1 : ℝ) / 12) := by
  -- Bound the twelfth root of the rank ratio below by one half.
  have hmpos : 0 < m := by linarith
  have hrpos : 0 < m / N := div_pos hmpos hN
  have hrlo : (1 : ℝ) / 2 ≤ m / N := by
    apply (le_div_iff₀ hN).2
    linarith
  have hrhi : m / N ≤ 1 := (div_le_one hN).2 hmN
  have hpow : m / N ≤ (m / N)^((1 : ℝ) / 12) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hrpos hrhi (by norm_num : (1 : ℝ) / 12 ≤ 1))
  have hroot : 0 < N^((1 : ℝ) / 12) := Real.rpow_pos_of_pos hN _
  have hratio : (1 : ℝ) / 2 ≤ m^((1 : ℝ) / 12) / N^((1 : ℝ) / 12) := by
    rw [← Real.div_rpow hmpos.le hN.le]
    exact hrlo.trans hpow
  -- Clear the positive denominator to compare the normalizations.
  have := (le_div_iff₀ hroot).1 hratio
  linarith

/-- The edge point at rank `N` expressed in the turning-point coordinate for
rank `m`, for use with `hermiteMode_outward_bound`. -/
theorem hermite_occupied_coordinate (N m u : ℝ) (hm : 0 < m) :
    2 * Real.sqrt N + N ^ (-(1 : ℝ) / 6) * u =
      2 * Real.sqrt m + m^(-(1 : ℝ) / 6) *
        (m^((1 : ℝ) / 6) *
          (2 * Real.sqrt N + N ^ (-(1 : ℝ) / 6) * u - 2 * Real.sqrt m)) := by
  -- The two powers of the positive rank cancel.
  have hc : m^(-(1 : ℝ) / 6) * m^((1 : ℝ) / 6) = 1 := by
    rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hm.le]
    exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hm _).ne'
  calc
    _ = 2 * Real.sqrt m + (2 * Real.sqrt N + N ^ (-(1 : ℝ) / 6) * u -
        2 * Real.sqrt m) := by ring
    _ = 2 * Real.sqrt m + (m^(-(1 : ℝ) / 6) * m^((1 : ℝ) / 6)) *
        (2 * Real.sqrt N + N ^ (-(1 : ℝ) / 6) * u - 2 * Real.sqrt m) := by rw [hc, one_mul]
    _ = _ := by ring

/-- The rank-`m` coordinate of an edge point above `-M` is also above `-M`
when `m` is in the upper half of the occupied ranks; this preserves the guard
of `hermiteMode_outward_bound`. -/
theorem hermite_occupied_coordinate_lower (N m M u : ℝ) (hN : 0 < N)
    (hm : N / 2 ≤ m) (hmN : m ≤ N) (hM : 0 ≤ M) (hu : -M ≤ u) :
    -M ≤ m^((1 : ℝ) / 6) *
      (2 * Real.sqrt N + N ^ (-(1 : ℝ) / 6) * u - 2 * Real.sqrt m) := by
  -- The coefficient of the spatial variable is a ratio in [0,1].
  have hmpos : 0 < m := by linarith
  have hratio := hermite_occupied_sixth_root_ratio N m hN hm hmN
  have hscale : m^((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6) =
      (m / N)^((1 : ℝ) / 6) := by
    rw [Real.div_rpow hmpos.le hN.le, div_eq_mul_inv,
      show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hN.le]
    simp only [div_eq_mul_inv]
  have hmul := mul_le_mul_of_nonneg_left hu
    (Real.rpow_nonneg (div_nonneg hmpos.le hN.le) ((1 : ℝ) / 6))
  have hMmul := mul_le_mul_of_nonneg_right hratio.2 hM
  -- The displacement between turning points is nonnegative.
  have hroot := Real.sqrt_le_sqrt hmN
  have hpos := Real.rpow_pos_of_pos hmpos ((1 : ℝ) / 6)
  have hgap : 0 ≤ m^((1 : ℝ) / 6) * (2 * Real.sqrt N - 2 * Real.sqrt m) :=
    mul_nonneg hpos.le (by linarith)
  rw [show m^((1 : ℝ) / 6) *
      (2 * Real.sqrt N + N ^ (-(1 : ℝ) / 6) * u - 2 * Real.sqrt m) =
      m^((1 : ℝ) / 6) * (2 * Real.sqrt N - 2 * Real.sqrt m) +
        (m^((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6)) * u by ring, hscale]
  nlinarith only [hmul, hMmul, hgap]

/-- In the upper occupied ranks the transformed coordinate controls both the
rank gap and the spatial variable, as needed for `hermiteMode_outward_bound`. -/
theorem hermite_occupied_coordinate_bound (N m M u : ℝ) (hN : 0 < N)
    (hm : N / 2 ≤ m) (hmN : m ≤ N) (hM : 0 ≤ M) (hu : -M ≤ u) :
    (N^(-(1 : ℝ) / 3) * (N - m) + u - M) / 2 ≤
      m^((1 : ℝ) / 6) *
        (2 * Real.sqrt N + N ^ (-(1 : ℝ) / 6) * u - 2 * Real.sqrt m) := by
  -- Separate the transformed spatial coefficient and the turning-point gap.
  have hmpos : 0 < m := by linarith
  have hratio := hermite_occupied_sixth_root_ratio N m hN hm hmN
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hgap := hermite_turning_point_gap N m hN hmpos.le hmN
  have hgap' := mul_le_mul_of_nonneg_left hgap
    (Real.rpow_nonneg hmpos.le ((1 : ℝ) / 6))
  have hscale : m^((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6) =
      (m / N)^((1 : ℝ) / 6) := by
    rw [Real.div_rpow hmpos.le hN.le,
      show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hN.le]
    simp only [div_eq_mul_inv]
  have hpower : N^((1 : ℝ) / 6) / Real.sqrt N = N^(-(1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hN]
    congr 1; norm_num
  have hgapscale : m^((1 : ℝ) / 6) / Real.sqrt N =
      (m / N)^((1 : ℝ) / 6) * N^(-(1 : ℝ) / 3) := by
    rw [← hpower, Real.div_rpow hmpos.le hN.le]
    field_simp
  have hgap_nonneg : 0 ≤ N^(-(1 : ℝ) / 3) * (N - m) :=
    mul_nonneg (Real.rpow_nonneg hN.le _) (sub_nonneg.mpr hmN)
  have hgapbound := mul_le_mul_of_nonneg_right hratio.1 hgap_nonneg
  have hspace := mul_le_mul_of_nonneg_right hratio.1 (show 0 ≤ u + M by linarith)
  have hspaceM := mul_le_mul_of_nonneg_right hratio.2 hM
  have hgrewrite : m^((1 : ℝ) / 6) * ((N - m) / Real.sqrt N) =
      (m / N)^((1 : ℝ) / 6) * (N^(-(1 : ℝ) / 3) * (N - m)) := by
    rw [← mul_assoc, ← hgapscale]
    ring
  rw [hgrewrite] at hgap'
  rw [show m^((1 : ℝ) / 6) *
      (2 * Real.sqrt N + N ^ (-(1 : ℝ) / 6) * u - 2 * Real.sqrt m) =
      m^((1 : ℝ) / 6) * (2 * (Real.sqrt N - Real.sqrt m)) +
        (m^((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6)) * u by ring, hscale]
  nlinarith only [hgap', hgapbound, hspace, hspaceM]

/-- Uniform upper-half occupied-mode estimate with independent rank and spatial
exponential factors, from `hermiteMode_outward_bound` (Adler–van Moerbeke,
Lemma 7.2 and Proposition 7.1). -/
theorem hermiteMode_occupied_upper_bound (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ m : ℕ, (N : ℝ) / 2 ≤ m → m < N → ∀ u : ℝ, -M ≤ u →
      (N : ℝ)^((1 : ℝ) / 12) *
          |hermiteMode m (2 * Real.sqrt (N : ℝ) + (N : ℝ)^(-(1 : ℝ) / 6) * u)| ≤
        C * Real.exp (-A * (N : ℝ)^(-(1 : ℝ) / 3) * ((N : ℝ) - m) - u) := by
  -- Choose an outward rate that leaves room for spatial decay.
  obtain ⟨C, hC, K, hK, hout⟩ := hermiteMode_outward_bound (2 * (A + 1)) M (by positivity) hM
  refine ⟨2 * C * Real.exp ((2 * A + 1) * M), by positivity, 2 * K, ?_⟩
  intro N hN m hm hmN u hu
  have hKreal : (K : ℝ) ≤ m := by
    have hnreal : (2 : ℝ) * K ≤ N := by exact_mod_cast hN
    linarith
  have hKm : K ≤ m := by exact_mod_cast hKreal
  have hNpos : 0 < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hmpos : 0 < (m : ℝ) := by linarith
  have hmle : (m : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt hmN)
  let v := (m : ℝ)^((1 : ℝ) / 6) *
    (2 * Real.sqrt (N : ℝ) + (N : ℝ)^(-(1 : ℝ) / 6) * u - 2 * Real.sqrt (m : ℝ))
  have hv := hermite_occupied_coordinate_lower (N : ℝ) m M u hNpos hm hmle hM hu
  have hvbound := hermite_occupied_coordinate_bound (N : ℝ) m M u hNpos hm hmle hM hu
  change ((N : ℝ)^(-(1 : ℝ) / 3) * ((N : ℝ) - m) + u - M) / 2 ≤ v at hvbound
  have hcoord := hermite_occupied_coordinate (N : ℝ) m u hmpos
  have hmode := hout m hKm v hv
  rw [← hcoord] at hmode
  have hpref := hermite_occupied_prefactor_le (N : ℝ) m hNpos hm hmle
  have hfactor : 0 ≤ (m : ℝ)^(-(1 : ℝ) / 3) * v^2 / 4 := by positivity
  have hgap : 0 ≤ (N : ℝ)^(-(1 : ℝ) / 3) * ((N : ℝ) - m) := by positivity
  -- The shifted lower bound on u absorbs the extra outward rate into a constant.
  have hexponent : -(2 * (A + 1)) * v - (m : ℝ)^(-(1 : ℝ) / 3) * v^2 / 4 ≤
      (2 * A + 1) * M + (-A * (N : ℝ)^(-(1 : ℝ) / 3) * ((N : ℝ) - m) - u) := by
    have hv' := mul_le_mul_of_nonneg_left hvbound (show 0 ≤ 2 * (A + 1) by positivity)
    have hshift := mul_nonneg hA.le (show 0 ≤ u + M by linarith)
    have hagap := mul_nonneg hgap (show 0 ≤ 1 by norm_num)
    nlinarith only [hv', hfactor, hshift, hagap, hM, hA]
  have hexp := Real.exp_le_exp.mpr hexponent
  rw [Real.exp_add] at hexp
  -- Transfer the normalization and the mode bound, then enlarge the exponential.
  calc
    _ ≤ (2 * (m : ℝ)^((1 : ℝ) / 12)) *
        |hermiteMode m (2 * Real.sqrt (N : ℝ) + (N : ℝ)^(-(1 : ℝ) / 6) * u)| :=
      mul_le_mul_of_nonneg_right hpref (abs_nonneg _)
    _ ≤ 2 * (C * Real.exp (-(2 * (A + 1)) * v -
        (m : ℝ)^(-(1 : ℝ) / 3) * v^2 / 4)) := by nlinarith only [hmode]
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 * C by positivity)
      nlinarith only [this]

/-- The quadratic term in `hermiteMode_outward_bound` becomes the square of
physical displacement after the rank-dependent coordinate change. -/
theorem hermite_occupied_quadratic_scaling (m Y : ℝ) (hm : 0 < m) :
    m^(-(1 : ℝ) / 3) * (m^((1 : ℝ) / 6) * Y)^2 = Y^2 := by
  -- The square of the sixth-root factor cancels the inverse third-root factor.
  have hsquare : (m^((1 : ℝ) / 6))^2 = m^((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    congr 1; norm_num
  rw [mul_pow, hsquare,
    show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hm.le,
    ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hm _).ne', one_mul]

/-- Below half the occupied ranks, the turning points are separated by a fixed
fraction of the larger square root, for the quadratic in
`hermiteMode_outward_bound`. -/
theorem hermite_occupied_lower_rank_gap (N m : ℝ) (hN : 0 ≤ N)
    (hm : 0 ≤ m) (hmN : m ≤ N / 2) :
    Real.sqrt N / 2 ≤ 2 * (Real.sqrt N - Real.sqrt m) := by
  -- Compare squared roots: sqrt(m) cannot exceed three quarters of sqrt(N).
  have hNroot := Real.sqrt_nonneg N
  have hmroot := Real.sqrt_nonneg m
  have hN2 := Real.sq_sqrt hN
  have hm2 := Real.sq_sqrt hm
  nlinarith [sq_nonneg (3 * Real.sqrt N / 4 - Real.sqrt m)]

/-- Below half rank, the squared displacement in `hermiteMode_outward_bound`
is bounded below linearly in the larger rank and shifted height. The negative
edge shift is at most one quarter of the larger square-root scale. -/
theorem hermite_occupied_lower_displacement_sq (N m M u : ℝ) (hN : 0 < N)
    (hm : 0 ≤ m) (hmN : m ≤ N / 2) (hu : -M ≤ u)
    (hshift : N ^ (-(1 : ℝ) / 6) * M ≤ Real.sqrt N / 4) :
    N / 16 + N^((1 : ℝ) / 3) * (u + M) / 2 ≤
      (2 * (Real.sqrt N - Real.sqrt m) + N ^ (-(1 : ℝ) / 6) * u)^2 := by
  -- Reserve one quarter of the larger square-root scale for the negative shift.
  have hgap := hermite_occupied_lower_rank_gap N m hN.le hm hmN
  have hb : 0 < N ^ (-(1 : ℝ) / 6) := Real.rpow_pos_of_pos hN _
  have hs : 0 ≤ u + M := by linarith
  have hroot := Real.sqrt_nonneg N
  have hlower : Real.sqrt N / 4 + N ^ (-(1 : ℝ) / 6) * (u + M) ≤
      2 * (Real.sqrt N - Real.sqrt m) + N ^ (-(1 : ℝ) / 6) * u := by linarith
  have hnonneg : 0 ≤ Real.sqrt N / 4 + N ^ (-(1 : ℝ) / 6) * (u + M) := by positivity
  have hsquared := (sq_le_sq₀ hnonneg (hnonneg.trans hlower)).2 hlower
  have hrootpow : Real.sqrt N * N ^ (-(1 : ℝ) / 6) = N^((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]
    congr 1; norm_num
  have hrootpow' := congrArg (fun x : ℝ => x * (u + M)) hrootpow
  have hN2 := Real.sq_sqrt hN.le
  have hspare : 0 ≤ (N ^ (-(1 : ℝ) / 6) * (u + M))^2 := sq_nonneg _
  -- Expand the square and discard its nonnegative final term.
  nlinarith only [hsquared, hN2, hrootpow', hspare]

open Filter in
/-- The displacement condition in `hermite_occupied_lower_displacement_sq`
holds eventually for any fixed nonnegative lower threshold. -/
theorem hermite_occupied_shift_eventually (M : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)^(-(1 : ℝ) / 6) * M ≤ Real.sqrt (N : ℝ) / 4 := by
  -- The ratio of the edge shift to the turning-point scale tends to zero.
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^(-(2 : ℝ) / 3) * M) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (2 : ℝ) / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, neg_div, zero_mul] using h.mul_const M
  have hsmall := (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4))
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0
  filter_upwards [hsmall, hpos] with N hsmall hpos
  have hroot : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hpos
  have hratio : (N : ℝ)^(-(1 : ℝ) / 6) / Real.sqrt (N : ℝ) =
      (N : ℝ)^(-(2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hpos]
    congr 1; norm_num
  have hmulfactor : (N : ℝ)^(-(1 : ℝ) / 6) =
      (N : ℝ)^(-(2 : ℝ) / 3) * Real.sqrt (N : ℝ) := by
    rw [← hratio, div_mul_cancel₀ _ hroot.ne']
  rw [hmulfactor]
  have := mul_le_mul_of_nonneg_right hsmall.le hroot.le
  nlinarith only [this]
open Filter in
/-- Below half rank and above the fixed cutoff of `hermiteMode_outward_bound`,
the actual modes have Gaussian rank decay and independent spatial decay. -/
theorem hermiteMode_occupied_lower_gaussian (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, 0 < K ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ m : ℕ, K ≤ m → (m : ℝ) ≤ (N : ℝ) / 2 →
      ∀ u : ℝ, -M ≤ u →
      (N : ℝ)^((1 : ℝ) / 12) *
          |hermiteMode m (2 * Real.sqrt (N : ℝ) + (N : ℝ)^(-(1 : ℝ) / 6) * u)| ≤
        C * (N : ℝ)^((1 : ℝ) / 12) *
          Real.exp (-(N : ℝ) / 64 - (u + M) / 8) := by
  -- Use the outward estimate at unit rate and select its fixed cutoff.
  obtain ⟨C, hC, K, hK, hout⟩ := hermiteMode_outward_bound 1 M zero_lt_one hM
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hermite_occupied_shift_eventually M)
  refine ⟨C, hC, K, max L 1, hK, ?_⟩
  intro N hN m hm hmN u hu
  have hshift := hL N (le_trans (le_max_left L 1) hN)
  have hNone : 1 ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_right L 1) hN)
  have hNpos : 0 < (N : ℝ) := by linarith
  have hmone : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hmpos : 0 < (m : ℝ) := by linarith
  let Y := 2 * (Real.sqrt (N : ℝ) - Real.sqrt (m : ℝ)) +
    (N : ℝ)^(-(1 : ℝ) / 6) * u
  let v := (m : ℝ)^((1 : ℝ) / 6) * Y
  have hYsq := hermite_occupied_lower_displacement_sq (N : ℝ) m M u hNpos
    (by positivity) hmN hu hshift
  change (N : ℝ) / 16 + (N : ℝ)^((1 : ℝ) / 3) * (u + M) / 2 ≤ Y^2 at hYsq
  have hgap := hermite_occupied_lower_rank_gap (N : ℝ) m hNpos.le (by positivity) hmN
  have hY : 0 ≤ Y := by
    dsimp only [Y]
    have hb : 0 < (N : ℝ)^(-(1 : ℝ) / 6) := Real.rpow_pos_of_pos hNpos _
    have hp := mul_le_mul_of_nonneg_left hu hb.le
    have hr := Real.sqrt_nonneg (N : ℝ)
    linarith
  have hv : 0 ≤ v := mul_nonneg (Real.rpow_nonneg (by positivity) _) hY
  -- The transformed coordinate lies in the outward estimate’s domain.
  have hvguard : -M ≤ v := by linarith
  have hcoord := hermite_occupied_coordinate (N : ℝ) m u hmpos
  have hveq : v = (m : ℝ)^((1 : ℝ) / 6) *
      (2 * Real.sqrt (N : ℝ) + (N : ℝ)^(-(1 : ℝ) / 6) * u - 2 * Real.sqrt (m : ℝ)) := by
    dsimp [v, Y]; ring
  rw [← hveq] at hcoord
  have hmode := hout m hm v hvguard
  rw [← hcoord] at hmode
  -- The displacement square retains decay in rank and shifted height.
  have hquadratic : (m : ℝ)^(-(1 : ℝ) / 3) * v^2 = Y^2 :=
    hermite_occupied_quadratic_scaling m Y hmpos
  have hscale : 1 ≤ (N : ℝ)^((1 : ℝ) / 3) := Real.one_le_rpow hNone (by norm_num)
  have hspatial := mul_le_mul_of_nonneg_right hscale (show 0 ≤ u + M by linarith)
  have hexponent : -(1 : ℝ) * v - (m : ℝ)^(-(1 : ℝ) / 3) * v^2 / 4 ≤
      -(N : ℝ) / 64 - (u + M) / 8 := by
    rw [hquadratic]
    nlinarith only [hYsq, hspatial, hv]
  have hexp := Real.exp_le_exp.mpr hexponent
  have hmroot : 1 ≤ (m : ℝ)^((1 : ℝ) / 12) := Real.one_le_rpow hmone (by norm_num)
  have hmode' : |hermiteMode m (2 * Real.sqrt (N : ℝ) +
      (N : ℝ)^(-(1 : ℝ) / 6) * u)| ≤ C * Real.exp (-(N : ℝ) / 64 - (u + M) / 8) := by
    have hleft := mul_le_mul_of_nonneg_right hmroot (abs_nonneg
      (hermiteMode m (2 * Real.sqrt (N : ℝ) + (N : ℝ)^(-(1 : ℝ) / 6) * u)))
    have hright := mul_le_mul_of_nonneg_left hexp hC.le
    linarith
  have hnorm : 0 ≤ (N : ℝ)^((1 : ℝ) / 12) := Real.rpow_nonneg hNpos.le _
  have := mul_le_mul_of_nonneg_left hmode' hnorm
  nlinarith only [this]

open Filter in
/-- The Gaussian rank decay in `hermiteMode_occupied_lower_gaussian` absorbs
both the edge normalization and any fixed occupied spectral rate. -/
theorem hermite_occupied_gaussian_absorbs (A : ℝ) (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)^((1 : ℝ) / 12) * Real.exp (-(N : ℝ) / 64) ≤
        Real.exp (-A * (N : ℝ)^(-(1 : ℝ) / 3) * (N : ℝ)) := by
  -- Half the Gaussian decay absorbs the polynomial edge normalization.
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((1 : ℝ) / 12) (1 / 128) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)^((1 : ℝ) / 12) * Real.exp (-(1 / 128 : ℝ) * N) ≤ 1 :=
    (ht.eventually_lt_const (by norm_num)).mono fun _ h => h.le
  -- The other half dominates the sublinear spectral clock exponent.
  have hpow := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hrate : ∀ᶠ N : ℕ in atTop, (N : ℝ)^(-(1 : ℝ) / 3) < 1 / (128 * A) := by
    simpa only [Function.comp_def, neg_div] using
      hpow.eventually_lt_const (show (0 : ℝ) < 1 / (128 * A) by positivity)
  have hN : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) := Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _
  filter_upwards [hp, hrate, hN] with N hp hrate hN
  have hclock : A * (N : ℝ)^(-(1 : ℝ) / 3) ≤ 1 / 128 := by
    have := (lt_div_iff₀ (show 0 < 128 * A by positivity)).1 hrate
    nlinarith
  have hexponent : -(1 / 128 : ℝ) * N ≤ -A * (N : ℝ)^(-(1 : ℝ) / 3) * N := by
    have := mul_le_mul_of_nonneg_right hclock hN
    linarith
  have he := Real.exp_le_exp.mpr hexponent
  have hepos := (Real.exp_pos (-(1 / 128 : ℝ) * N)).le
  calc
    _ = ((N : ℝ)^((1 : ℝ) / 12) * Real.exp (-(1 / 128 : ℝ) * N)) *
        Real.exp (-(1 / 128 : ℝ) * N) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    _ ≤ Real.exp (-(1 / 128 : ℝ) * N) := by nlinarith only [hp, hepos]
    _ ≤ _ := he

open Filter in
/-- The lower-half occupied modes above the fixed cutoff obey any prescribed
spectral rate, with a separate spatial factor, by
`hermiteMode_occupied_lower_gaussian` and `hermite_occupied_gaussian_absorbs`. -/
theorem hermiteMode_occupied_lower_bound (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, 0 < K ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ m : ℕ, K ≤ m → (m : ℝ) ≤ (N : ℝ) / 2 →
      ∀ u : ℝ, -M ≤ u →
      (N : ℝ)^((1 : ℝ) / 12) *
          |hermiteMode m (2 * Real.sqrt (N : ℝ) + (N : ℝ)^(-(1 : ℝ) / 6) * u)| ≤
        C * Real.exp (-A * (N : ℝ)^(-(1 : ℝ) / 3) * ((N : ℝ) - m) - u / 8) := by
  -- Select the Gaussian mode estimate and the eventual prefactor absorption.
  obtain ⟨C, hC, K, L, hK, hmode⟩ := hermiteMode_occupied_lower_gaussian M hM
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hermite_occupied_gaussian_absorbs A hA)
  refine ⟨C, hC, K, max L T, hK, ?_⟩
  intro N hN m hm hmN u hu
  have hb := hmode N (le_trans (le_max_left L T) hN) m hm hmN u hu
  have ha := hT N (le_trans (le_max_right L T) hN)
  have hclock : 0 ≤ A * (N : ℝ)^(-(1 : ℝ) / 3) * (m : ℝ) := by positivity
  have hexponent : -A * (N : ℝ)^(-(1 : ℝ) / 3) * (N : ℝ) - (u + M) / 8 ≤
      -A * (N : ℝ)^(-(1 : ℝ) / 3) * ((N : ℝ) - m) - u / 8 := by
    nlinarith only [hclock, hM]
  have he := Real.exp_le_exp.mpr hexponent
  -- Multiply the rank and spatial factors, then compare their exponents.
  have hx : 0 ≤ Real.exp (-(u + M) / 8) := (Real.exp_pos _).le
  have hamul := mul_le_mul_of_nonneg_right ha hx
  have hc := mul_le_mul_of_nonneg_left hamul hC.le
  rw [← Real.exp_add] at hc
  simp only [neg_div, ← sub_eq_add_neg] at hc
  have hc' := mul_le_mul_of_nonneg_left he hC.le
  simp only [neg_div] at hc'
  calc
    _ ≤ C * (N : ℝ)^((1 : ℝ) / 12) *
      Real.exp (-(N : ℝ) / 64 - (u + M) / 8) := hb
    _ = C * ((N : ℝ)^((1 : ℝ) / 12) * Real.exp (-(N : ℝ) / 64) *
      Real.exp (-(u + M) / 8)) := by rw [sub_eq_add_neg, Real.exp_add]; simp only [neg_div]; ring
    _ ≤ _ := by
      convert le_trans hc hc' using 1 <;> simp only [neg_div]

open Filter Asymptotics Polynomial in
/-- Each fixed Hermite mode has Gaussian decay by `hermiteMode_normalization` and
polynomial growth at infinity. -/
theorem hermiteMode_fixed_gaussian (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    |PathLaws.hermiteMode m x| ≤ C * Real.exp (-(x^2/8)) := by
  let p : Polynomial ℝ := (hermite m).map (algebraMap ℤ ℝ)
  let d : ℝ := (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ / Real.sqrt (m.factorial : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  -- Polynomial growth is dominated by a Gaussian factor.
  have ht : Tendsto (fun x : ℝ => p.eval x * Real.exp (-(1/8 : ℝ) * x^2)) atTop (𝓝 0) := by
    have hp : p.eval =O[atTop] (fun x : ℝ => x ^ p.natDegree) := by
      have h := Polynomial.isBigO_atTop_of_degree_le p (Polynomial.X ^ p.natDegree)
        (by simpa only [Polynomial.degree_X_pow] using p.degree_le_natDegree)
      simpa only [Polynomial.eval_X_pow] using h
    have hl := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := (1/8 : ℝ)) (by norm_num)
      p.natDegree)
    have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/2 :
      ℝ) < 0))
    have hb := hp.mul (isBigO_refl (fun x : ℝ => Real.exp (-(1/8 : ℝ)*x^2)) atTop)
    have hl' : (fun x : ℝ => x ^ p.natDegree * Real.exp (-(1/8 : ℝ) * x^2)) =o[atTop]
        (fun x : ℝ => Real.exp (-(1/2 : ℝ) * x)) := by
      simpa only [Real.rpow_natCast] using hl
    exact (hb.trans_isLittleO hl').tendsto_zero_of_tendsto he
  -- Split the Gaussian in the exact mode normalization into two equal factors.
  refine ⟨d, hd, ?_⟩
  have ht' : Tendsto (fun x : ℝ => |p.eval x * Real.exp (-(1/8 : ℝ) * x^2)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using ht.abs
  have hb := ht'.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hb] with x hx
  have hp : p.eval x = aeval x (hermite m) := by
    simp only [p, Polynomial.eval_map, Polynomial.aeval_def]
  have he : Real.exp (-(x^2/4)) = Real.exp (-(1/8 : ℝ)*x^2) * Real.exp (-(x^2/8)) := by
    rw [← Real.exp_add]
    congr 1; ring
  rw [hp] at hx
  rw [PathLaws.hermiteMode_normalization, he]
  have hnormal : 0 < Real.sqrt (m.factorial : ℝ) := by positivity
  have hconst : 0 < (Real.sqrt (Real.sqrt (2 * Real.pi)))⁻¹ := by positivity
  simp only [abs_div, abs_mul, abs_of_pos hnormal, abs_of_pos hconst, abs_of_pos (Real.exp_pos _)]
  dsimp only [d]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hx
  have hprod := mul_le_mul_of_nonneg_right hx.le (show 0 ≤ d * Real.exp (-(x^2/8)) by positivity)
  dsimp only [d] at hprod
  convert hprod using 1 <;> ring
open Filter in
/-- A finite collection of modes has one Gaussian bound, by
`hermiteMode_fixed_gaussian`. -/
theorem hermiteMode_finite_gaussian (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, m < K →
      |hermiteMode m x| ≤ C * Real.exp (-(x^2/8)) := by
  classical
  -- Choose the fixed-mode constants and take their finite sum.
  choose c hc hbound using hermiteMode_fixed_gaussian
  let C := 1 + ∑ m ∈ Finset.range K, c m
  have hC : 0 < C := by
    dsimp [C]
    have := Finset.sum_nonneg (s := Finset.range K) (f := c) (fun i _ => (hc i).le)
    linarith
  refine ⟨C, hC, ?_⟩
  have hall : ∀ᶠ x : ℝ in atTop, ∀ m ∈ Finset.range K,
      |hermiteMode m x| ≤ c m * Real.exp (-(x^2/8)) :=
    (Filter.eventually_all_finset _).2 (fun m _ => hbound m)
  filter_upwards [hall] with x hx m hm
  have hmem : m ∈ Finset.range K := Finset.mem_range.2 hm
  have hsum : c m ≤ ∑ j ∈ Finset.range K, c j :=
    Finset.single_le_sum (fun j _ => (hc j).le) hmem
  have hCbound : c m ≤ C := by dsimp [C]; linarith
  exact (hx m hmem).trans (mul_le_mul_of_nonneg_right hCbound (Real.exp_pos _).le)

open Filter in
/-- The finitely many modes below a fixed cutoff satisfy the occupied bound,
using `hermiteMode_finite_gaussian` and `hermite_occupied_gaussian_absorbs`. -/
theorem hermiteMode_occupied_finite_bound (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ m : ℕ, m < K →
      ∀ u : ℝ, -M ≤ u →
      (N : ℝ)^((1 : ℝ) / 12) *
        |hermiteMode m (2 * Real.sqrt (N : ℝ) + (N : ℝ)^(-(1 : ℝ) / 6) * u)| ≤
      C * Real.exp (-A * (N : ℝ)^(-(1 : ℝ) / 3) * ((N : ℝ) - m) - u / 8) := by
  -- Select a common Gaussian bound, and ensure the edge point is in its domain.
  obtain ⟨C, hC, hgauss⟩ := hermiteMode_finite_gaussian K
  obtain ⟨B, hB⟩ := eventually_atTop.1 hgauss
  have hroot : ∀ᶠ N : ℕ in atTop, B ≤ Real.sqrt (N : ℝ) / 2 := by
    have ht := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R
      := ℝ))).eventually_ge_atTop (2 * B)
    filter_upwards [ht] with N hn
    change 2 * B ≤ Real.sqrt (N : ℝ) at hn
    linarith
  have hshift := hermite_occupied_shift_eventually M
  have habsorb := hermite_occupied_gaussian_absorbs A hA
  have hpos : ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1
  have hall := hroot.and (hshift.and (habsorb.and hpos))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hall
  refine ⟨C, hC, T, ?_⟩
  intro N hN m hm u hu
  obtain ⟨hroot, hshift, habsorb, hN⟩ := hT N hN
  let b := (N : ℝ)^(-(1 : ℝ) / 6)
  let x := 2 * Real.sqrt (N : ℝ) + b * u
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hs : 0 ≤ u + M := by linarith
  have hrootpos : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hlow : Real.sqrt (N : ℝ) / 2 + b * (u + M) ≤ x := by
    dsimp only [x]; change b * M ≤ _ at hshift
    linarith
  have hlowpos : 0 ≤ Real.sqrt (N : ℝ) / 2 + b * (u + M) := by positivity
  have hxb : B ≤ x := by
    have := mul_nonneg hb.le hs
    linarith
  have hsq := (sq_le_sq₀ hlowpos (hlowpos.trans hlow)).2 hlow
  have hpower : Real.sqrt (N : ℝ) * b = (N : ℝ)^((1 : ℝ) / 3) := by
    dsimp [b]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
    congr 1; norm_num
  have hpowers := congrArg (fun z : ℝ => z * (u + M)) hpower
  have hroot2 := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
  have hspare := sq_nonneg (b * (u + M))
  have hpow : 1 ≤ (N : ℝ)^((1 : ℝ) / 3) := Real.one_le_rpow hN (by norm_num)
  have hspatial := mul_le_mul_of_nonneg_right hpow hs
  -- The physical Gaussian supplies both rank and spatial decay.
  have hexp : -(x^2 / 8) ≤ -(N : ℝ) / 64 - (u + M) / 8 := by
    nlinarith only [hsq, hpowers, hroot2, hspare, hspatial, hN]
  have hg := (hB x hxb) m hm
  have hg' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC.le
  have hmode := le_trans hg hg'
  have hfactor : 0 ≤ (N : ℝ)^((1 : ℝ) / 12) := Real.rpow_nonneg (by positivity) _
  have hmul := mul_le_mul_of_nonneg_left hmode hfactor
  have hsp : 0 ≤ Real.exp (-(u + M) / 8) := (Real.exp_pos _).le
  have hrank := mul_le_mul_of_nonneg_right habsorb hsp
  have hclock : 0 ≤ A * (N : ℝ)^(-(1 : ℝ) / 3) * (m : ℝ) := by positivity
  have hexp2 : -A * (N : ℝ)^(-(1 : ℝ) / 3) * N - (u + M) / 8 ≤
      -A * (N : ℝ)^(-(1 : ℝ) / 3) * ((N : ℝ) - m) - u / 8 := by nlinarith only [hclock, hM]
  have hf := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp2) hC.le
  -- Combine the Gaussian prefactor with the spectral and spatial factors.
  calc
    _ ≤ (N : ℝ)^((1 : ℝ) / 12) * (C * Real.exp (-(N : ℝ) / 64 - (u + M) / 8)) := hmul
    _ = C * ((N : ℝ)^((1 : ℝ) / 12) * Real.exp (-(N : ℝ) / 64) *
      Real.exp (-(u + M) / 8)) := by rw [sub_eq_add_neg, Real.exp_add]; simp only [neg_div]; ring
    _ ≤ C * (Real.exp (-A * (N : ℝ)^(-(1 : ℝ) / 3) * N) * Real.exp (-(u + M) / 8)) :=
      mul_le_mul_of_nonneg_left hrank hC.le
    _ ≤ _ := by rw [← Real.exp_add]; convert hf using 1; simp only [neg_div, sub_eq_add_neg]
open Filter in
/-- Auxiliary estimate for Adler–van Moerbeke, Lemma 7.2 and Proposition 7.1.
The occupied modes decay exponentially in scaled rank gap and height,
by `hermiteMode_outward_bound` and the polynomial Gaussian formula. -/
theorem hermiteMode_occupied_bound (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ m < N, ∀ u : ℝ, -M ≤ u →
      (N : ℝ)^((1 : ℝ) / 12) *
        |hermiteMode m (2 * Real.sqrt N + (N : ℝ)^(-(1 : ℝ) / 6) * u)| ≤
      C * Real.exp (-A * (N : ℝ)^(-(1 : ℝ) / 3) * ((N : ℝ) - m) - u / 8) := by
  obtain ⟨C₁, h₁, T₁, b₁⟩ := hermiteMode_occupied_upper_bound A M hA hM
  obtain ⟨C₂, h₂, K, T₂, _, b₂⟩ := hermiteMode_occupied_lower_bound A M hA hM
  obtain ⟨C₃, h₃, T₃, b₃⟩ := hermiteMode_occupied_finite_bound A M hA hM K
  -- Sum the constants and take a common eventual rank threshold.
  refine ⟨C₁ * Real.exp M + C₂ + C₃, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop T₂, eventually_ge_atTop T₃]
    with N hN₁ hN₂ hN₃
  intro m hm u hu
  have hC : 0 ≤ C₁ * Real.exp M := by positivity
  by_cases hhigh : (N : ℝ) / 2 ≤ m
  · refine (b₁ N hN₁ m hhigh hm u hu).trans ?_
    -- Weaken the upper-rank spatial rate using the common height cutoff.
    have h := Real.exp_le_exp.mpr (show -u + u / 8 ≤ M by linarith only [hu, hM])
    rw [show -A * (N : ℝ)^(-(1 : ℝ) / 3) * ((N : ℝ) - m) - u =
      (-A * (N : ℝ)^(-(1 : ℝ) / 3) * ((N : ℝ) - m) - u / 8) + (-u + u / 8) by ring,
      Real.exp_add, mul_comm _ (Real.exp (-u + u / 8)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left h h₁.le]) (Real.exp_pos
      _).le
  · by_cases hcut : K ≤ m
    · refine (b₂ N hN₂ m hcut (le_of_not_ge hhigh) u hu).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · refine (b₃ N hN₃ m (lt_of_not_ge hcut) u hu).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
end PathLaws
