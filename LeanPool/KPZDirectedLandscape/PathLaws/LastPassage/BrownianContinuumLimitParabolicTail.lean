/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicContinuumFloor
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicGridPointTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFiniteDistributions

/-! # Brownian continuum limit parabolic tail -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PathLaws.DL

/-- The inclusive row count differs from the physical time gap by at most two
mesh units, by `brownian_floor_time_error` (DOV `E:last-pass`). -/
theorem brownian_continuum_inclusive_rows_error (n t s : ℝ)
    (hn : 0 < n) (hts : t ≤ s) :
    |(((⌊s * n⌋ - ⌊t * n⌋).toNat + 1 : ℕ) : ℝ) / n - (s - t)| ≤ 2 / n := by
  -- The floor difference is nonnegative, so its natural cast is exact.
  have hf : ⌊t * n⌋ ≤ ⌊s * n⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right hts hn.le)
  have hc : (((⌊s * n⌋ - ⌊t * n⌋).toNat : ℕ) : ℝ) =
      (⌊s * n⌋ : ℝ) - (⌊t * n⌋ : ℝ) := by
    have h := Int.toNat_of_nonneg (sub_nonneg.mpr hf)
    exact_mod_cast h
  -- The two discarded fractions and the inclusive row bound the error.
  have ht := brownian_floor_time_error n t hn
  have hs := brownian_floor_time_error n s hn
  rw [mul_comm n t] at ht
  rw [mul_comm n s] at hs
  push_cast
  rw [hc]
  simp only [add_div, sub_div]
  have h2 : 2 / n = 2 * (1 / n) := by ring
  rw [h2]
  apply abs_le.mpr
  constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]

/-- The inclusive row density tends to the physical gap, by
`brownian_continuum_inclusive_rows_error` (DOV `E:last-pass`). -/
theorem brownian_continuum_inclusive_rows_tendsto (t s : ℝ) (hts : t ≤ s) :
    Tendsto (fun n : ℕ => (((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋).toNat + 1 : ℕ) : ℝ) /
      (n : ℝ)) atTop (𝓝 (s - t)) := by
  -- The two-mesh error tends to zero along positive natural scales.
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hn).const_mul 2
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [hn.eventually_gt_atTop 0] with n hnpos
  simpa only [Real.dist_eq] using brownian_continuum_inclusive_rows_error (n : ℝ) t s hnpos hts

/-- The rescaled one-point fluctuation factor tends to the one-third power
of the time gap, by `brownian_continuum_inclusive_rows_tendsto` and the
physical endpoints in DOV `E:last-pass`. -/
theorem brownian_continuum_fluctuation_scale_tendsto (x y t s : ℝ) (hts : t < s) :
    Tendsto (fun n : ℕ =>
      Real.sqrt (s - t + 2 * (y - x) * (n : ℝ) ^ (-(1 : ℝ) / 3)) *
      ((((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋).toNat + 1 : ℕ) : ℝ) /
        (n : ℝ)) ^ (-(1 : ℝ) / 6)) atTop (𝓝 ((s - t) ^ ((1 : ℝ) / 3))) := by
  have hg : 0 < s - t := sub_pos.mpr hts
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- The spatial correction vanishes, while the inclusive row density tends to the gap.
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hn
  have hd : Tendsto (fun n : ℕ => s - t + 2 * (y - x) *
      (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 (s - t)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hp.const_mul (2 * (y - x)))
  have hq := brownian_continuum_inclusive_rows_tendsto t s hts.le
  have hlim := hd.sqrt.mul (hq.rpow_const (p := -(1 : ℝ) / 6) (Or.inl (ne_of_gt hg)))
  -- Combine the two limiting powers at the positive time gap.
  have he : Real.sqrt (s - t) * (s - t) ^ (-(1 : ℝ) / 6) =
      (s - t) ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hg]
    congr 1; norm_num
  simpa only [he] using hlim

/-- Every sublinear power times the inclusive row error tends to zero, by
`brownian_continuum_inclusive_rows_error` (DOV `E:last-pass`). -/
theorem brownian_continuum_scaled_rows_error_tendsto (t s a : ℝ)
    (hts : t ≤ s) (ha : a < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a *
      (((((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋).toNat + 1 : ℕ) : ℝ) /
        (n : ℝ)) - (s - t))) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- A sublinear power divided by n vanishes.
  have hp : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (a - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 1 - a by linarith)).comp hn
    have he : -(1 - a) = a - 1 := by ring
    simpa only [Function.comp_def, he, mul_zero] using h.const_mul 2
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hp
  filter_upwards [hn.eventually_gt_atTop 0] with n hnpos
  have hb := brownian_continuum_inclusive_rows_error (n : ℝ) t s hnpos hts
  have hnpa : 0 ≤ (n : ℝ) ^ a := Real.rpow_nonneg hnpos.le _
  have he : (n : ℝ) ^ a * (2 / (n : ℝ)) = 2 * (n : ℝ) ^ (a - 1) := by
    rw [Real.rpow_sub hnpos, Real.rpow_one]
    ring
  simpa only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hnpa, he] using
    mul_le_mul_of_nonneg_left hb hnpa

/-- The scaled difference of the square roots converges to the spatial
correction, using `brownian_continuum_scaled_rows_error_tendsto` and the
physical endpoints of DOV `E:last-pass`. -/
theorem brownian_continuum_sqrt_difference_tendsto (x y t s : ℝ) (hts : t < s) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3) *
      (Real.sqrt (((((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋).toNat + 1 : ℕ) : ℝ) /
        (n : ℝ))) - Real.sqrt (s - t + 2 * (y - x) *
          (n : ℝ) ^ (-(1 : ℝ) / 3)))) atTop
      (𝓝 (-(y - x) / Real.sqrt (s - t))) := by
  let q : ℕ → ℝ := fun n => (((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋).toNat + 1 : ℕ) : ℝ) / n
  let d : ℕ → ℝ := fun n => s - t + 2 * (y - x) * (n : ℝ) ^ (-(1 : ℝ) / 3)
  have hg : 0 < s - t := sub_pos.mpr hts
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq : Tendsto q atTop (𝓝 (s - t)) :=
    brownian_continuum_inclusive_rows_tendsto t s hts.le
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hn
  have hd : Tendsto d atTop (𝓝 (s - t)) := by
    simpa only [d, mul_zero, add_zero] using tendsto_const_nhds.add (hp.const_mul (2 * (y - x)))
  have hden : Tendsto (fun n => Real.sqrt (q n) + Real.sqrt (d n)) atTop
      (𝓝 (2 * Real.sqrt (s - t))) := by
    convert hq.sqrt.add hd.sqrt using 1; simp only [two_mul]
  have hden0 : 2 * Real.sqrt (s - t) ≠ 0 := by positivity
  have he := brownian_continuum_scaled_rows_error_tendsto t s ((1 : ℝ) / 3) hts.le (by norm_num)
  have hnum : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3) * (q n - (s - t)) -
      2 * (y - x)) atTop (𝓝 (0 - 2 * (y - x))) := he.sub tendsto_const_nhds
  have hlim := hnum.div hden hden0
  have htarget : (0 - 2 * (y - x)) / (2 * Real.sqrt (s - t)) =
      -(y - x) / Real.sqrt (s - t) := by ring
  rw [htarget] at hlim
  -- Rationalize once both square roots have positive sum.
  apply hlim.congr'
  filter_upwards [hn.eventually_gt_atTop 0,
    hq.eventually (eventually_gt_nhds hg), hd.eventually (eventually_gt_nhds hg)] with n hnpos hqn
      hdn
  have hsum : Real.sqrt (q n) + Real.sqrt (d n) ≠ 0 := by positivity
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have hsq1 := Real.sq_sqrt hqn.le
  have hsq2 := Real.sq_sqrt hdn.le
  change ((n : ℝ) ^ ((1 : ℝ) / 3) * (q n - (s - t)) - 2 * (y - x)) /
      (Real.sqrt (q n) + Real.sqrt (d n)) =
    (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.sqrt (q n) - Real.sqrt (d n))
  have hsquares : (Real.sqrt (q n) + Real.sqrt (d n)) *
      (Real.sqrt (q n) - Real.sqrt (d n)) = q n - d n := by
    nlinarith only [hsq1, hsq2]
  have hm := congrArg (fun z : ℝ => (n : ℝ) ^ ((1 : ℝ) / 3) * z) hsquares
  have hp2 := congrArg (fun z : ℝ => 2 * (y - x) * z) hpow
  dsimp only [d] at hm
  field_simp [hsum]
  dsimp only [d]
  nlinarith only [hm, hp2]

/-- The literal inclusive-row shape has the parabolic limit, by
`brownian_continuum_sqrt_difference_tendsto` and
`brownian_continuum_scaled_rows_error_tendsto` (DOV `E:last-pass`). -/
theorem brownian_continuum_center_tendsto (x y t s : ℝ) (hts : t < s) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3) *
      (((((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋).toNat + 1 : ℕ) : ℝ) /
        (n : ℝ)) - (s - t) -
        (Real.sqrt (((((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋).toNat + 1 : ℕ) : ℝ) /
          (n : ℝ))) - Real.sqrt (s - t + 2 * (y - x) *
            (n : ℝ) ^ (-(1 : ℝ) / 3))) ^ 2)) atTop
      (𝓝 (-(y - x) ^ 2 / (s - t))) := by
  have hg : 0 < s - t := sub_pos.mpr hts
  -- The floor error vanishes at the two-thirds scale.
  have he := brownian_continuum_scaled_rows_error_tendsto t s ((2 : ℝ) / 3) hts.le (by norm_num)
  have hs := (brownian_continuum_sqrt_difference_tendsto x y t s hts).pow 2
  have hl := he.sub hs
  have hlimit : 0 - (-(y - x) / Real.sqrt (s - t)) ^ 2 =
      -(y - x) ^ 2 / (s - t) := by
    have hsq := Real.sq_sqrt hg.le
    have hs0 : Real.sqrt (s - t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
    field_simp
    nlinarith only [hsq]
  rw [hlimit] at hl
  -- The square of the one-third power is the two-thirds power.
  apply hl.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n hn
  have hp : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hn.le]
    congr 1; norm_num
  rw [mul_pow, hp]
  ring

/-- The physical one-point fluctuation scale reduces to the row-density
factor, as in `brownian_slice_one_point_tail` and DOV `E:last-pass`. -/
theorem brownian_continuum_fluctuation_scale_identity (n k D : ℝ)
    (hn : 0 < n) (hk : 0 ≤ k) :
    n ^ ((1 : ℝ) / 6) * (Real.sqrt D * k ^ (-(1 : ℝ) / 6)) =
      Real.sqrt D * (k / n) ^ (-(1 : ℝ) / 6) := by
  -- Write k as n times its density and cancel the powers of n.
  have hq : 0 ≤ k / n := div_nonneg hk hn.le
  have hkq : k = n * (k / n) := by field_simp
  have hp : n ^ ((1 : ℝ) / 6) * n ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hn]
    norm_num
  nth_rw 1 [hkq]
  rw [Real.mul_rpow hn.le hq]
  calc
    _ = (n ^ ((1 : ℝ) / 6) * n ^ (-(1 : ℝ) / 6)) *
      (Real.sqrt D * (k / n) ^ (-(1 : ℝ) / 6)) := by ring
    _ = _ := by rw [hp, one_mul]

/-- Completing the square gives the exact finite one-point shape, including
its row-density correction, from the shape in `brownian_slice_one_point_tail`
and the centering in DOV `E:last-pass`. -/
theorem brownian_continuum_shape_identity (n k H D : ℝ)
    (hn : 0 < n) (hk : 0 ≤ k) (hD : 0 ≤ D) :
    n ^ ((1 : ℝ) / 6) * (2 * Real.sqrt (k * D) - Real.sqrt n * (H + D)) =
      n ^ ((2 : ℝ) / 3) * (k / n - H - (Real.sqrt (k / n) - Real.sqrt D) ^ 2) := by
  have hq : 0 ≤ k / n := div_nonneg hk hn.le
  have hkq : k = n * (k / n) := by field_simp
  have hroot : Real.sqrt (k * D) = Real.sqrt n * Real.sqrt (k / n) * Real.sqrt D := by
    nth_rw 1 [hkq]
    rw [Real.sqrt_mul (mul_nonneg hn.le hq), Real.sqrt_mul hn.le]
  have hq2 := Real.sq_sqrt hq
  have hD2 := Real.sq_sqrt hD
  have hp : n ^ ((1 : ℝ) / 6) * Real.sqrt n = n ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
    norm_num
  -- Expand the completed square and combine the normalization powers.
  rw [hroot, ← hp]
  have hpoly : 2 * Real.sqrt (k / n) * Real.sqrt D - (H + D) =
      k / n - H - (Real.sqrt (k / n) - Real.sqrt D) ^ 2 := by
    nlinarith only [hq2, hD2]
  rw [← hpoly]
  ring

/-- The literal continuum readout has the finite-sample one-point tail about
its exact shape, by `brownian_slice_one_point_tail` and
`brownian_public_reference_model_law` (DOV `E:last-pass`). -/
theorem brownian_continuum_one_point_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n x y t s : ℝ) (hn : 1 ≤ n) (hts : t < s)
      (hrows : -⌊s * n⌋ ≤ -⌊t * n⌋)
      (horder : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤
        s + 2 * y * n ^ (-(1 : ℝ) / 3))
      (_hd : 0 < s - t + 2 * (y - x) * n ^ (-(1 : ℝ) / 3))
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ m : ℝ, 0 ≤ m →
      μ.real {ω | m * (Real.sqrt (s - t + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) *
        ((((-⌊t * n⌋ - -⌊s * n⌋).toNat + 1 : ℕ) : ℝ) / n) ^ (-(1 : ℝ) / 6)) ≤
        |brownianPublicContinuumReadout B n x y t s hn hts hrows horder ω -
          n ^ ((2 : ℝ) / 3) *
            ((((-⌊t * n⌋ - -⌊s * n⌋).toNat + 1 : ℕ) : ℝ) / n - (s - t) -
              (Real.sqrt ((((-⌊t * n⌋ - -⌊s * n⌋).toNat + 1 : ℕ) : ℝ) / n) -
                Real.sqrt (s - t + 2 * (y - x) * n ^ (-(1 : ℝ) / 3))) ^ 2)|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, ht⟩ := brownian_slice_one_point_tail
  refine ⟨K, c, hK, hc, ?_⟩
  intro n x y t s hn hts hrows horder hd Ω _ μ _ B hB hind m hm
  let ℓ : ℤ := -⌊t * n⌋
  let p : ℕ+ := ⟨(ℓ - -⌊s * n⌋).toNat + 1, by omega⟩
  let D : ℝ := s - t + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
  let A : ℝ := t + 2 * x * n ^ (-(1 : ℝ) / 3)
  have hn0 : 0 < n := by linarith
  have hD : 0 < D := hd
  obtain ⟨P, hP0, hP, hPi⟩ := brownian_public_reference_model_law μ B hB hind p.val
  let : IsProbabilityMeasure P := hP0
  have hextra : ∀ i : Fin p.val, ℓ + 1 ≠ ℓ - (i.val : ℤ) := by
    intro i
    have hi := Int.natCast_nonneg i.val
    omega
  -- The reference model transfers the bulk bound to these literal rows and duration.
  obtain ⟨_, hmass⟩ := (ht p D.toNNReal (by exact_mod_cast (Real.toNNReal_pos.mpr hD))
    μ B hB hind ℓ 0 (ℓ + 1) A 0 P hP hPi m hm).1 hextra
  rw [Real.coe_toNNReal D hD.le] at hmass
  have hscale := brownian_continuum_fluctuation_scale_identity n (p.val : ℝ) D hn0 (by positivity)
  have hshape := brownian_continuum_shape_identity n (p.val : ℝ) (s-t) D hn0 (by positivity) hD.le
  have hread (ω : Ω) : brownianPublicContinuumReadout B n x y t s hn hts hrows horder ω =
      n ^ ((1 : ℝ) / 6) * (prefixSliceValue B p ℓ A D.toNNReal ω -
        Real.sqrt n * ((s-t) + D)) := by
    -- The prefix interval is exactly the physical interval of the readout.
    simp only [brownianPublicContinuumReadout, prefixSliceValue, Real.coe_toNNReal D hD.le]
    dsimp [p, ℓ, A, D]
    congr 2 <;> congr 1 <;> ring_nf
  have hset : {ω | m * (Real.sqrt D * (p.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
      |prefixSliceValue B p ℓ A D.toNNReal ω - 2 * Real.sqrt ((p.val : ℝ) * D)|} =
      {ω | m * (Real.sqrt D * ((p.val : ℝ) / n) ^ (-(1 : ℝ) / 6)) ≤
      |brownianPublicContinuumReadout B n x y t s hn hts hrows horder ω -
        n ^ ((2 : ℝ) / 3) * ((p.val : ℝ) / n - (s-t) -
          (Real.sqrt ((p.val : ℝ) / n) - Real.sqrt D) ^ 2)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hread, ← hshape, ← hscale]
    have hnscale : 0 < n ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn0 _
    have heq : n ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B p ℓ A D.toNNReal ω - Real.sqrt n * ((s - t) + D)) -
        n ^ ((1 : ℝ) / 6) * (2 * Real.sqrt ((p.val : ℝ) * D) - Real.sqrt n * ((s-t) + D)) =
        n ^ ((1 : ℝ) / 6) * (prefixSliceValue B p ℓ A D.toNNReal ω -
          2 * Real.sqrt ((p.val : ℝ) * D)) := by ring
    rw [heq, abs_mul, abs_of_pos hnscale]
    constructor <;> intro h
    · nlinarith only [mul_le_mul_of_nonneg_left h hnscale.le]
    · exact (mul_le_mul_iff_left₀ hnscale).mp (by nlinarith only [h])
  rw [hset] at hmass
  exact hmass

/-- The original finite-sample fluctuation scale tends to the one-third power
of the physical time gap, by `brownian_continuum_fluctuation_scale_identity`
and `brownian_continuum_fluctuation_scale_tendsto` (DOV `E:last-pass`). -/
theorem brownian_continuum_original_scale_tendsto (x y t s : ℝ) (hts : t < s) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 6) *
      (Real.sqrt (s - t + 2 * (y - x) * (n : ℝ) ^ (-(1 : ℝ) / 3)) *
        (((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋).toNat + 1 : ℕ) : ℝ) ^
          (-(1 : ℝ) / 6))) atTop (𝓝 ((s - t) ^ ((1 : ℝ) / 3))) := by
  -- On positive natural scales the exact cancellation identifies the factors.
  apply (brownian_continuum_fluctuation_scale_tendsto x y t s hts).congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n hn
  exact (brownian_continuum_fluctuation_scale_identity (n : ℝ)
    (((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋).toNat + 1 : ℕ) : ℝ)
    (s - t + 2 * (y - x) * (n : ℝ) ^ (-(1 : ℝ) / 3)) hn (by positivity)).symm

-- Equality of scales transports all literal guards by proof irrelevance.
private theorem continuum_readout_scale_congr {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (n n' x y t s : ℝ) (he : n = n') (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hts : t < s) (hr : -⌊s * n⌋ ≤ -⌊t * n⌋)
    (hr' : -⌊s * n'⌋ ≤ -⌊t * n'⌋)
    (ho : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n ^ (-(1 : ℝ) / 3))
    (ho' : t + 2 * x * n' ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n' ^ (-(1 : ℝ) / 3)) (ω : Ω) :
    brownianPublicContinuumReadout B n x y t s hn hts hr ho ω =
      brownianPublicContinuumReadout B n' x y t s hn' hts hr' ho' ω := by
  subst n'
  rfl

-- Once the padding threshold is reached, the selected index is the original index.
private theorem finite_continuum_eq_readout {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (z : {z : Fin 4 → ℝ // z 2 < z 3}) (n : ℕ)
    (hn : 1 ≤ (n : ℝ)) (hr : -⌊z.val 3 * (n : ℝ)⌋ ≤ -⌊z.val 2 * (n : ℝ)⌋)
    (ho : z.val 2 + 2 * z.val 0 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
      z.val 3 + 2 * z.val 1 * (n : ℝ) ^ (-(1 : ℝ) / 3))
    (hstart : brownianSequenceStart (R₀ (finiteEvaluationRectangle z))
      (a₀ (finiteEvaluationRectangle z)) (b₀ (finiteEvaluationRectangle z))
      (c₀ (finiteEvaluationRectangle z)) (d₀ (finiteEvaluationRectangle z))
      (hR₀ _) (hab₀ _) (hbc₀ _) (hcd₀ _) ≤ n) (ω : Ω) :
    brownianFiniteContinuumEvaluation B (fun _ : Fin 1 => z) n ω 0 =
      brownianPublicContinuumReadout B n (z.val 0) (z.val 1) (z.val 2) (z.val 3)
        hn z.property hr ho ω := by
  let i := finiteEvaluationRectangle z
  let k := n - brownianSequenceStart (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
    (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i)
  let p : strictTimeRectangle i := ⟨z.val, mem_finiteEvaluationRectangle z⟩
  have he : brownianSequenceIndex (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
      (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) k = (n : ℝ) := by
    rw [brownianSequenceIndex_eq]
    exact_mod_cast Nat.add_sub_of_le hstart
  simp only [brownianFiniteContinuumEvaluation, ite_eq_left hstart]
  change brownianSequenceContinuumEvaluation (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
    (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) B k p ω = _
  unfold brownianSequenceContinuumEvaluation
  exact continuum_readout_scale_congr B _ _ _ _ _ _ he _ hn _ _ hr _ ho ω

-- Portmanteau transfers an eventual uniform bound on an open event.
private theorem limit_open_event_bound {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    (P : ProbabilityMeasure E) (Pn : ℕ → ProbabilityMeasure E)
    (hP : Tendsto Pn atTop (𝓝 P)) (G : Set E) (hG : IsOpen G)
    (a : ENNReal) (ha : ∀ᶠ n in atTop, (Pn n : Measure E) G ≤ a) :
    (P : Measure E) G ≤ a := by
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP hG
  have hb := Filter.liminf_le_liminf ha
  simpa only [Filter.liminf_const] using hlim.trans hb

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- A certified global limit law has the parabolically centered absolute one-point
tail, by `brownian_continuum_one_point_tail`,
`brownian_continuum_finite_distributions_subseq`, and open-set portmanteau
(DOV §11). -/
theorem brownian_continuum_limit_one_point_abs_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : ℤ → Ω → C(ℝ, ℝ)),
      (∀ j, IsTwoSidedBrownianReal (W j) μ) → iIndepFun W μ →
      ∀ (P : ProbabilityMeasure C({z : Fin 4 → ℝ // z 2 < z 3}, ℝ))
        (φ : ℕ → ℕ), StrictMono φ →
      (∀ (m : ℕ) (z : Fin m → {z : Fin 4 → ℝ // z 2 < z 3}),
        TendstoInDistribution
          (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
          atTop (fun g : C({z : Fin 4 → ℝ // z 2 < z 3}, ℝ) => fun j => g (z j))
          (fun _ => μ.completion) P.toMeasure) →
      ∀ (z : {z : Fin 4 → ℝ // z 2 < z 3}) (m : ℝ), 0 ≤ m →
        P.toMeasure.real {g | 3 * m * (z.val 3 - z.val 2) ^ ((1 : ℝ) / 3) <
          |g z + (z.val 1 - z.val 0) ^ 2 / (z.val 3 - z.val 2)|} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  -- Fix the universal finite-sample constants and retain the common global law.
  obtain ⟨K, c, hK, hc, hfinite⟩ := brownian_continuum_one_point_tail
  refine ⟨max K 1, c, lt_of_lt_of_le hK (le_max_left _ _), hc, ?_⟩
  intro Ω _ μ _ W hW hind P φ hφ hfd z m hm
  by_cases hm0 : m = 0
  · -- At zero the probability bound is one.
    subst m
    simpa only [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), mul_zero,
      neg_zero, Real.exp_zero, mul_one] using
      (measureReal_le_one (μ := P.toMeasure)).trans (le_max_right K 1)
  · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    let x := z.val 0
    let y := z.val 1
    let t := z.val 2
    let s := z.val 3
    let H := s - t
    let a := H ^ ((1 : ℝ) / 3)
    let C : ℝ := -(y-x)^2 / H
    let q : ℕ → ℝ := fun n => (((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋).toNat + 1 : ℕ) : ℝ) / n
    let D : ℕ → ℝ := fun n => H + 2 * (y-x) * (n : ℝ) ^ (-(1 : ℝ) / 3)
    let center : ℕ → ℝ := fun n => (n : ℝ) ^ ((2 : ℝ)/3) *
      (q n - H - (Real.sqrt (q n) - Real.sqrt (D n))^2)
    let scale : ℕ → ℝ := fun n => Real.sqrt (D n) * (q n) ^ (-(1 : ℝ)/6)
    have hH : 0 < H := sub_pos.mpr z.property
    have ha : 0 < a := Real.rpow_pos_of_pos hH _
    have hφtop := hφ.tendsto_atTop
    have hnat : Tendsto (fun n : ℕ => (φ n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
      hφtop
    -- The literal centers and scales converge along the same subsequence.
    have hcenter : Tendsto (fun n => center (φ n)) atTop (𝓝 C) :=
      (brownian_continuum_center_tendsto x y t s z.property).comp hφtop
    have hscale : Tendsto (fun n => scale (φ n)) atTop (𝓝 a) :=
      (brownian_continuum_fluctuation_scale_tendsto x y t s z.property).comp hφtop
    have hp : Tendsto (fun n => (φ n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      simpa only [neg_div, Function.comp_def] using
        (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp hnat
    have hD : Tendsto (fun n => D (φ n)) atTop (𝓝 H) := by
      simpa only [D, mul_zero, add_zero] using tendsto_const_nhds.add (hp.const_mul (2*(y-x)))
    -- Project the singleton finite-distribution convergence to a real law.
    let G : Set ℝ := {v | 3*m*a < |v - C|}
    have hG : IsOpen G := isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
    let V := fun n (ω : NullMeasurableSpace Ω μ) =>
      brownianFiniteContinuumEvaluation W (fun _ : Fin 1 => z) (φ n) ω 0
    let Z := fun g : C({z : Fin 4 → ℝ // z 2 < z 3}, ℝ) => g z
    have hdist : TendstoInDistribution V atTop Z (fun _ => μ.completion) P.toMeasure := by
      simpa only [V, Z, Function.comp_def] using
        (hfd 1 (fun _ : Fin 1 => z)).continuous_comp (continuous_apply (0 : Fin 1))
    let Q : ProbabilityMeasure ℝ := ⟨P.toMeasure.map Z, inferInstance⟩
    let Qn : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μ.completion.map (V n), inferInstance⟩
    have hweak : Tendsto Qn atTop (𝓝 Q) := hdist.tendsto
    have hdiff : Tendsto (fun n => |center (φ n) - C|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hcenter.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ
        => C) atTop (𝓝 C))).abs
    have hmargin := hdiff.eventually (eventually_lt_nhds (show (0 : ℝ) < m*a by positivity))
    have hsmall := hscale.eventually (eventually_lt_nhds (show a < 2*a by linarith))
    have hpos := hD.eventually (eventually_gt_nhds hH)
    have hstart := hφtop.eventually_ge_atTop (brownianSequenceStart
      (R₀ (finiteEvaluationRectangle z)) (a₀ (finiteEvaluationRectangle z))
      (b₀ (finiteEvaluationRectangle z)) (c₀ (finiteEvaluationRectangle z))
      (d₀ (finiteEvaluationRectangle z)) (hR₀ _) (hab₀ _) (hbc₀ _) (hcd₀ _))
    -- Eventually the center and scale margins place the open event inside the finite tail.
    have hupper : ∀ᶠ n in atTop, (Qn n : Measure ℝ) G ≤
        ENNReal.ofReal (K * Real.exp (-c * m ^ ((3 : ℝ)/2))) := by
      filter_upwards [hnat.eventually_ge_atTop 1, hmargin, hsmall, hpos, hstart] with n hn hmargin
        hsmall hd hstart
      have hrows : -⌊s * (φ n : ℝ)⌋ ≤ -⌊t * (φ n : ℝ)⌋ := by
        have hf := Int.floor_mono (mul_le_mul_of_nonneg_right (show t ≤ s from z.property.le)
            (show (0 : ℝ)
          ≤ φ n by positivity))
        omega
      have horder : t + 2*x*(φ n : ℝ)^(-(1 : ℝ) / 3) ≤
          s + 2*y*(φ n : ℝ)^(-(1 : ℝ) / 3) := by dsimp [D, H] at hd; linarith
      have ht := hfinite (φ n : ℝ) x y t s hn z.property hrows horder hd μ W hW hind m hm
      have hre (ω : Ω) := finite_continuum_eq_readout W z (φ n) hn hrows horder hstart ω
      have hsub : {ω : NullMeasurableSpace Ω μ | V n ω ∈ G} ⊆
          {ω : NullMeasurableSpace Ω μ | m * scale (φ n) ≤ |brownianPublicContinuumReadout W (φ n :
            ℝ) x y t s
            hn z.property hrows horder ω - center (φ n)|} := by
        intro ω hω
        change Ω at ω
        change 3*m*a < |V n ω - C| at hω
        change 3 * m * a <
          |brownianFiniteContinuumEvaluation W (fun _ : Fin 1 => z) (φ n) ω 0 - C| at hω
        rw [hre] at hω
        change 3*m*a < |brownianPublicContinuumReadout W (φ n : ℝ) x y t s hn z.property hrows
            horder ω -
          C| at hω
        change m * scale (φ n) ≤ |brownianPublicContinuumReadout W (φ n : ℝ) x y t s hn z.property
            hrows
          horder ω - center (φ n)|
        have htri := abs_sub_abs_le_abs_sub
          (brownianPublicContinuumReadout W (φ n : ℝ) x y t s hn z.property hrows horder ω - C)
          (brownianPublicContinuumReadout W (φ n : ℝ) x y t s hn z.property hrows horder ω - center
              (φ n))
        have hcb : |center (φ n) - C| < m * a := hmargin
        have heq : brownianPublicContinuumReadout W (φ n : ℝ) x y t s hn z.property hrows horder ω -
            C -
            (brownianPublicContinuumReadout W (φ n : ℝ) x y t s hn z.property hrows horder ω -
                center (φ
              n)) = center (φ n) - C := by ring
        rw [heq] at htri
        have hle := le_abs_self (|brownianPublicContinuumReadout W (φ n : ℝ) x y t s hn z.property
            hrows
          horder ω - C| -
          |brownianPublicContinuumReadout W (φ n : ℝ) x y t s hn z.property hrows horder ω - center
              (φ n)|)
        nlinarith [mul_lt_mul_of_pos_left hsmall hmpos]
      change μ.completion.map (V n) G ≤ _
      rw [Measure.map_apply_of_aemeasurable (hdist.forall_aemeasurable n) hG.measurableSet]
      have hmono : μ.completion {ω | V n ω ∈ G} ≤
          μ {ω : NullMeasurableSpace Ω μ | m * scale (φ n) ≤ |brownianPublicContinuumReadout W (φ n
            : ℝ) x y t s
            hn z.property hrows horder ω - center (φ n)|} := measure_mono hsub
      apply hmono.trans
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      apply ENNReal.ofReal_le_ofReal
      change μ.real {ω : Ω | m * scale (φ n) ≤ |brownianPublicContinuumReadout W (φ n : ℝ) x y t s
        hn z.property hrows horder ω - center (φ n)|} ≤ _
      simpa only [scale, center, q, D, H, x, y, t, s, neg_sub_neg] using ht
    -- Portmanteau transfers the uniform bound to the actual limit law.
    have hbound := limit_open_event_bound Q Qn hweak G hG _ hupper
    change P.toMeasure.map Z G ≤ _ at hbound
    rw [Measure.map_apply_of_aemeasurable hdist.aemeasurable_limit hG.measurableSet] at hbound
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    have hreal2 : P.toMeasure.real {g | 3*m*a < |g z - C|} ≤ K * Real.exp (-c * m ^ ((3 : ℝ)/2))
      := hreal
    change P.toMeasure.real {g | 3*m*a < |g z + (y-x)^2 / H|} ≤ _
    have hset : {g : C({z : Fin 4 → ℝ // z 2 < z 3}, ℝ) | 3*m*a < |g z + (y-x)^2 / H|} = {g | 3*m*a
      < |g z - C|} := by
      ext g; simp only [Set.mem_ofPred_eq, C]; ring_nf
    rw [hset]
    exact hreal2.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.exp_nonneg _))

/-- The common global limit law has the parabolically centered one-point
upper tail, by `brownian_continuum_limit_one_point_abs_tail` and
`brownian_continuum_finite_distributions_subseq` (DOV §11). -/
theorem brownian_continuum_limit_one_point_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : ℤ → Ω → C(ℝ, ℝ)),
      (∀ j, IsTwoSidedBrownianReal (W j) μ) → iIndepFun W μ →
      ∃ P : ProbabilityMeasure C({z : Fin 4 → ℝ // z 2 < z 3}, ℝ),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ (m : ℕ) (z : Fin m → {z : Fin 4 → ℝ // z 2 < z 3}),
        TendstoInDistribution
          (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
          atTop (fun g : C({z : Fin 4 → ℝ // z 2 < z 3}, ℝ) => fun j => g (z j))
          (fun _ => μ.completion) P.toMeasure) ∧
      ∀ (z : {z : Fin 4 → ℝ // z 2 < z 3}) (m : ℝ), 0 ≤ m →
        P.toMeasure.real {g | 3 * m * (z.val 3 - z.val 2) ^ ((1 : ℝ) / 3) <
          g z + (z.val 1 - z.val 0) ^ 2 / (z.val 3 - z.val 2)} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  -- Obtain the common certified law and apply its absolute tail bound.
  obtain ⟨K, c, hK, hc, habs⟩ := brownian_continuum_limit_one_point_abs_tail
  refine ⟨K, c, hK, hc, ?_⟩
  intro Ω _ μ _ W hW hind
  obtain ⟨P, φ, hφ, hfd⟩ := brownian_continuum_finite_distributions_subseq μ W hW hind
  refine ⟨P, φ, hφ, hfd, ?_⟩
  intro z m hm
  -- The upper event is contained in the absolute deviation event.
  have hsub : {g : C({z : Fin 4 → ℝ // z 2 < z 3}, ℝ) |
     3 * m * (z.val 3 - z.val 2) ^ ((1 : ℝ) / 3) <
       g z + (z.val 1 - z.val 0) ^ 2 / (z.val 3 - z.val 2)} ⊆
     {g | 3 * m * (z.val 3 - z.val 2) ^ ((1 : ℝ) / 3) <
       |g z + (z.val 1 - z.val 0) ^ 2 / (z.val 3 - z.val 2)|} := by
    intro g hg
    change 3 * m * (z.val 3 - z.val 2) ^ ((1 : ℝ) / 3) <
      g z + (z.val 1 - z.val 0) ^ 2 / (z.val 3 - z.val 2) at hg
    change 3 * m * (z.val 3 - z.val 2) ^ ((1 : ℝ) / 3) < |g z +
        (z.val 1 - z.val 0) ^ 2 / (z.val 3 - z.val 2)|
    exact lt_of_lt_of_le hg (le_abs_self _)
  exact (measureReal_mono hsub).trans (habs μ W hW hind P φ hφ hfd z m hm)

end PathLaws.DL
