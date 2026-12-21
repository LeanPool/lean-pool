/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceMarginal
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortSliceTransport

/-! # Brownian public short slice -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

-- The finite-row dilation ratio is comparable to the physical duration.
private theorem short_slice_ratio_bounds {n r p : ℝ} (hn : 1 ≤ n)
    (hr : 1 / n ≤ r) (hp : p = n * r + 1) :
    0 < r ∧ p / n = r + 1 / n ∧ p / n ≤ 2 * r := by
  have hnpos : 0 < n := by linarith
  have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
  refine ⟨hrpos, ?_, ?_⟩
  · rw [hp]
    field_simp
  · rw [hp]
    have h : (n * r + 1) / n = r + 1 / n := by field_simp
    rw [h]
    linarith

-- At duration r, the one-point shape dominates the public linear center.
private theorem short_slice_shape_lower {n r p : ℝ} (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hp : p = n * r + 1) :
    2 * Real.sqrt n * r ≤ 2 * Real.sqrt (p * r) := by
  have hcomp : n * r * r ≤ p * r := by rw [hp]; nlinarith
  have hs := Real.sqrt_le_sqrt hcomp
  rw [Real.sqrt_mul (mul_nonneg hn hr), Real.sqrt_mul hn,
    mul_assoc, Real.mul_self_sqrt hr] at hs
  nlinarith

-- Dilation by the square root of the row-to-mesh ratio gives the exact center.
private theorem short_slice_recenter {n r p x t : ℝ} (hn : 0 < n)
    (hp : 0 < p) (hgrid : p = n * r + 1) :
    n ^ ((1 : ℝ) / 6) * (x - Real.sqrt n * (r + t)) -
        n ^ (-(1 : ℝ) / 3) =
      (p / n) ^ ((1 : ℝ) / 3) * (p ^ ((1 : ℝ) / 6) *
        (x / Real.sqrt (p / n) - Real.sqrt p * (1 + t / (Real.sqrt (p / n)) ^ 2))) := by
  let ρ : ℝ := p / n
  have hρ : 0 < ρ := div_pos hp hn
  have hpn : p = n * ρ := by dsimp [ρ]; field_simp
  have hρr : ρ = r + 1 / n := by dsimp [ρ]; rw [hgrid]; field_simp
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hsp : Real.sqrt p = Real.sqrt n * Real.sqrt ρ := by
    rw [hpn, Real.sqrt_mul hn.le]
  -- Combine the three powers arising from dilation and normalization.
  have hscale : n ^ ((1 : ℝ) / 6) * Real.sqrt ρ * p ^ (-(1 : ℝ) / 6) =
      ρ ^ ((1 : ℝ) / 3) := by
    rw [hpn, Real.mul_rpow hn.le hρ.le, Real.sqrt_eq_rpow]
    rw [show n ^ ((1 : ℝ) / 6) * ρ ^ ((1 : ℝ) / 2) *
        (n ^ (-(1 : ℝ) / 6) * ρ ^ (-(1 : ℝ) / 6)) =
        (n ^ ((1 : ℝ) / 6) * n ^ (-(1 : ℝ) / 6)) *
        (ρ ^ ((1 : ℝ) / 2) * ρ ^ (-(1 : ℝ) / 6)) by ring]
    rw [← Real.rpow_add hn, ← Real.rpow_add hρ]
    norm_num
  have hcorrection : n ^ ((1 : ℝ) / 6) / Real.sqrt n = n ^ (-(1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn]
    norm_num
  have hpp : 0 < p ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hp _
  have hfactor : ρ ^ ((1 : ℝ) / 3) =
      n ^ ((1 : ℝ) / 6) * Real.sqrt ρ / p ^ ((1 : ℝ) / 6) := by
    rw [← hscale, show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hp.le]
    ring
  have hsq : (Real.sqrt ρ) ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hcenter : Real.sqrt n * ρ = Real.sqrt n * r + 1 / Real.sqrt n := by
    rw [hρr]
    field_simp [hsn.ne']
    nlinarith [Real.sq_sqrt hn.le]
  -- The extra row contributes precisely n^(-1/3), uniformly in time.
  change n ^ ((1 : ℝ) / 6) * (x - Real.sqrt n * (r + t)) -
      n ^ (-(1 : ℝ) / 3) = ρ ^ ((1 : ℝ) / 3) * (p ^ ((1 : ℝ) / 6) *
        (x / Real.sqrt ρ - Real.sqrt p * (1 + t / (Real.sqrt ρ) ^ 2)))
  rw [hfactor, ← hcorrection, hsq, hsp]
  field_simp [hs.ne', hpp.ne', hρ.ne', hsn.ne']
  rw [hsq]
  field_simp [hsn.ne'] at hcenter
  nlinarith [congrArg (fun z : ℝ => z * ρ) hcenter]

-- The compact duration bound converts cube-root scales to the public sixth-root scale.
private theorem short_slice_power_bounds {b n r p : ℝ} (hn : 1 ≤ n)
    (hr : 1 / n ≤ r) (hrb : r ≤ 2 * b) (hp : p = n * r + 1) :
    n ^ (-(1 : ℝ) / 3) ≤ r ^ ((1 : ℝ) / 3) ∧
    (p / n) ^ ((1 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 * b) ^ ((1 : ℝ) / 6) *
        r ^ ((1 : ℝ) / 6) := by
  have hnpos : 0 < n := by linarith
  obtain ⟨hrpos, _, hratio⟩ := short_slice_ratio_bounds hn hr hp

  -- Monotonicity at the mesh scale controls the exact centering correction.
  have hmesh := Real.rpow_le_rpow (one_div_pos.mpr hnpos).le hr
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hinv : (1 / n) ^ ((1 : ℝ) / 3) = n ^ (-(1 : ℝ) / 3) := by
    rw [one_div, Real.inv_rpow hnpos.le]
    convert (Real.rpow_neg hnpos.le ((1 : ℝ) / 3)).symm using 1; norm_num
  rw [hinv] at hmesh
  refine ⟨hmesh, ?_⟩
  have hρnonneg : 0 ≤ p / n := by rw [hp]; positivity
  have hratio_pow := Real.rpow_le_rpow hρnonneg hratio
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hrpow := Real.rpow_le_rpow hrpos.le hrb
    (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hsplit : r ^ ((1 : ℝ) / 3) = r ^ ((1 : ℝ) / 6) * r ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hrpos]
    congr 1; norm_num
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hrpos.le, hsplit] at hratio_pow
  calc
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) *
        (r ^ ((1 : ℝ) / 6) * r ^ ((1 : ℝ) / 6)) := hratio_pow
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) *
        ((2 * b) ^ ((1 : ℝ) / 6) * r ^ ((1 : ℝ) / 6)) := by
      gcongr
    _ = _ := by ring

-- Above unit height, both terms in the scaled-tail minimum dominate a^(3/4).
private theorem short_slice_exponent_lower {p a : ℝ} (hp : 1 ≤ p) (ha : 1 ≤ a) :
    a ^ ((3 : ℝ) / 4) ≤ min (a ^ ((3 : ℝ) / 2))
      ((p ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 4)) := by
  have haexp : a ^ ((3 : ℝ) / 4) ≤ a ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have hp1 : 1 ≤ p ^ ((1 : ℝ) / 3) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hp (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hp2 : 1 ≤ (p ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hp1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  exact le_min haexp (by nlinarith [Real.rpow_nonneg (show 0 ≤ a by linarith) ((3 : ℝ) / 4)])

-- Transport the simultaneous scaled suffix event and recenter it in public units.
private theorem short_slice_upper_raw :
    ∃ D c Q : ℝ, 0 < D ∧ 0 < c ∧ 0 ≤ Q ∧
      ∀ (n r : ℝ), 1 ≤ n → 1 / n ≤ r →
      ∀ (p : ℕ+), (p.val : ℝ) = n * r + 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ (j : ℤ) (C : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel p.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel p.val => M.val i) P →
      ∀ a : ℝ, 0 ≤ a →
      ∃ G : Set Ω, NullMeasurableSet G μ ∧
        μ.real Gᶜ ≤ D * Real.exp (-c * min (a ^ ((3 : ℝ) / 2))
          (((p.val : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) * a ^ ((3 : ℝ) / 4))) ∧
        ∀ ω ∈ G, ∀ t : ℝ≥0,
          n ^ ((1 : ℝ) / 6) * (suffixSliceValue B p j C t ω - Real.sqrt n * (r + (t : ℝ))) ≤
            n ^ (-(1 : ℝ) / 3) + ((p.val : ℝ) / n) ^ ((1 : ℝ) / 3) * (Q + a) := by
  obtain ⟨D, c, Q, hD, hc, hQ, ht⟩ := brownian_slice_short_scaled_tail
  refine ⟨D, c, Q, hD, hc, hQ, ?_⟩
  intro n r hn hr p hp Ω _ μ _ B hB hind j C P _ hP hPi a ha
  have hnpos : 0 < n := by linarith
  have hppos : 0 < (p.val : ℝ) := by exact_mod_cast p.pos
  have hρ : 0 < (p.val : ℝ) / n := div_pos hppos hnpos
  have hs : 0 < Real.sqrt ((p.val : ℝ) / n) := Real.sqrt_pos.2 hρ
  have hextra : ∀ i : Fin p.val, j - 1 ≠ j + (i.val : ℤ) := by
    intro i
    have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
    omega
  -- The unused row j - 1 gives the same suffix marginal law on the physical sample.
  have htail := (ht p μ B hB hind (j - 2) j (j - 1) 0 C P hP hPi
    (Real.sqrt ((p.val : ℝ) / n)) a hs ha).2 hextra
  let E : Set Ω := {ω | ∃ t : ℝ≥0, Q + a < (p.val : ℝ) ^ ((1 : ℝ) / 6) *
    (suffixSliceValue B p j C t ω / Real.sqrt ((p.val : ℝ) / n) -
      Real.sqrt p.val * (1 + (t : ℝ) / (Real.sqrt ((p.val : ℝ) / n)) ^ 2))}
  change NullMeasurableSet E μ ∧ _ at htail
  refine ⟨Eᶜ, htail.1.compl, ?_, ?_⟩
  · simpa only [compl_compl] using htail.2
  · intro ω hω t
    have hscaled : (p.val : ℝ) ^ ((1 : ℝ) / 6) *
        (suffixSliceValue B p j C t ω / Real.sqrt ((p.val : ℝ) / n) -
          Real.sqrt p.val * (1 + (t : ℝ) / (Real.sqrt ((p.val : ℝ) / n)) ^ 2)) ≤ Q + a := by
      by_contra h
      exact hω ⟨t, lt_of_not_ge h⟩
    have hid := short_slice_recenter hnpos hppos hp (x := suffixSliceValue B p j C t ω) (t := (t :
      ℝ))
    have hmul := mul_le_mul_of_nonneg_left hscaled (Real.rpow_nonneg hρ.le ((1 : ℝ) / 3))
    linarith

-- The one-point absolute tail supplies a completed lower good set at duration r.
private theorem short_slice_lower_raw :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (n r : ℝ), 1 ≤ n → 1 / n ≤ r →
      ∀ (p : ℕ+), (p.val : ℝ) = n * r + 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ (j : ℤ) (C : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel p.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel p.val => M.val i) P →
      ∀ a : ℝ, 0 ≤ a →
      ∃ G : Set Ω, NullMeasurableSet G μ ∧
        μ.real Gᶜ ≤ K * Real.exp (-c * a ^ ((3 : ℝ) / 2)) ∧
        ∀ ω ∈ G,
          -a * (n ^ ((1 : ℝ) / 6) * (Real.sqrt r * (p.val : ℝ) ^ (-(1 : ℝ) / 6))) ≤
            n ^ ((1 : ℝ) / 6) *
              (suffixSliceValue B p j C r.toNNReal ω - Real.sqrt n * (r + r)) := by
  obtain ⟨K, c, hK, hc, ht⟩ := brownian_slice_one_point_tail
  refine ⟨K, c, hK, hc, ?_⟩
  intro n r hn hr p hp Ω _ μ _ B hB hind j C P _ hP hPi a ha
  have hnpos : 0 < n := by linarith
  have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
  have htime : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hrpos.le
  have hextra : ∀ i : Fin p.val, j - 1 ≠ j + (i.val : ℤ) := by
    intro i
    have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
    omega
  -- Pull back the measurable one-point event using an unused suffix row.
  have htail := (ht p r.toNNReal (by exact_mod_cast (show (0 : ℝ) < (r.toNNReal : ℝ) by rw [htime];
    exact hrpos)) μ B hB hind
    (j - 2) j (j - 1) 0 C P hP hPi a ha).2 hextra
  rw [htime] at htail
  let E : Set Ω := {ω | a * (Real.sqrt r * (p.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
    |suffixSliceValue B p j C r.toNNReal ω - 2 * Real.sqrt ((p.val : ℝ) * r)|}
  change NullMeasurableSet E μ ∧ _ at htail
  refine ⟨Eᶜ, htail.1.compl, ?_, ?_⟩
  · simpa only [compl_compl] using htail.2
  · intro ω hω
    have habs : |suffixSliceValue B p j C r.toNNReal ω - 2 * Real.sqrt ((p.val : ℝ) * r)| <
        a * (Real.sqrt r * (p.val : ℝ) ^ (-(1 : ℝ) / 6)) := lt_of_not_ge hω
    have hshape := short_slice_shape_lower hnpos.le hrpos.le hp
    have hraw := (abs_lt.mp habs).1
    have hnorm := mul_le_mul_of_nonneg_left (le_of_lt hraw)
      (Real.rpow_nonneg hnpos.le ((1 : ℝ) / 6))
    -- Compare the exact one-point shape with the linear public center.
    nlinarith [Real.rpow_nonneg hnpos.le ((1 : ℝ) / 6)]

-- The one-point fluctuation scale is at most r^(1/3).
private theorem short_slice_lower_scale {n r p : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hp : p = n * r + 1) :
    n ^ ((1 : ℝ) / 6) * (Real.sqrt r * p ^ (-(1 : ℝ) / 6)) ≤
      r ^ ((1 : ℝ) / 3) := by
  have hp0 : 0 < p := by rw [hp]; positivity
  have hratio : n / p ≤ 1 / r := by
    apply (div_le_div_iff₀ hp0 hr).2
    rw [hp]
    nlinarith
  have hpow := Real.rpow_le_rpow (div_nonneg hn.le hp0.le) hratio
    (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hinv : (1 / r) ^ ((1 : ℝ) / 6) = r ^ (-(1 : ℝ) / 6) := by
    rw [one_div, Real.inv_rpow hr.le]
    convert (Real.rpow_neg hr.le ((1 : ℝ) / 6)).symm using 1; norm_num
  rw [hinv, Real.div_rpow hn.le hp0.le] at hpow
  have hsplit : r ^ (-(1 : ℝ) / 6) * Real.sqrt r = r ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr]
    congr 1; norm_num
  calc
    _ = (n ^ ((1 : ℝ) / 6) / p ^ ((1 : ℝ) / 6)) * Real.sqrt r := by
      rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hp0.le]
      ring
    _ ≤ r ^ (-(1 : ℝ) / 6) * Real.sqrt r :=
      mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg r)
    _ = _ := hsplit

/-- The public-coordinate short-slice tails follow from
`brownian_slice_short_scaled_tail` and `brownian_slice_one_point_tail`; see
`runs/DL-PUBLIC-SLICE-447/spec.md`, quantitative short-slice estimate. -/
theorem brownian_public_short_slice_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (n r : ℝ), 1 ≤ n → 1 / n ≤ r → r ≤ 2 * b →
      ∀ (p : ℕ+), (p.val : ℝ) = n * r + 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ (j : ℤ) (C : ℝ)
      (P : Measure (StationaryOCY.LastPassageModel p.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel p.val => M.val i) P →
      ∀ a : ℝ, 0 ≤ a →
      ∃ Gu Gl : Set Ω, NullMeasurableSet Gu μ ∧ NullMeasurableSet Gl μ ∧
        μ.real Guᶜ ≤ K * Real.exp (-c * a ^ ((3 : ℝ) / 4)) ∧
        (∀ ω ∈ Gu, ∀ t : ℝ≥0,
          n ^ ((1 : ℝ) / 6) * (suffixSliceValue B p j C t ω - Real.sqrt n * (r + (t : ℝ))) ≤
            K * (1 + a) * r ^ ((1 : ℝ) / 6)) ∧
        μ.real Glᶜ ≤ K * Real.exp (-c * a ^ ((3 : ℝ) / 2)) ∧
        (∀ ω ∈ Gl,
          -K * (1 + a) * r ^ ((1 : ℝ) / 6) ≤
            n ^ ((1 : ℝ) / 6) *
              (suffixSliceValue B p j C r.toNNReal ω - Real.sqrt n * (r + r))) := by
  obtain ⟨D, cu, Q, hD, hcu, hQ, hu⟩ := short_slice_upper_raw
  obtain ⟨L, cl, hL, hcl, hl⟩ := short_slice_lower_raw
  let R : ℝ := (2 * b) ^ ((1 : ℝ) / 6)
  let H : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) * R
  let K : ℝ := D + L + 1 + R + H * (Q + 1)
  let c : ℝ := min cu cl
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hH : 0 < H := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hR
  have hK : 0 < K := by dsimp [K]; positivity
  have hc : 0 < c := lt_min hcu hcl
  refine ⟨K, c, hK, hc, ?_⟩
  intro n r hn hr hrb p hp Ω _ μ _ B hB hind j C P _ hP hPi a ha
  have hnpos : 0 < n := by linarith
  obtain ⟨hrpos, _, _⟩ := short_slice_ratio_bounds hn hr hp
  have hp1 : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.pos
  have hpow0 : 0 ≤ r ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hrpos.le _
  have hcompact := Real.rpow_le_rpow hrpos.le hrb (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hsplit : r ^ ((1 : ℝ) / 3) = r ^ ((1 : ℝ) / 6) * r ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hrpos]
    congr 1; norm_num
  have hthird : r ^ ((1 : ℝ) / 3) ≤ R * r ^ ((1 : ℝ) / 6) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hcompact hpow0
  obtain ⟨hmesh, hratio⟩ := short_slice_power_bounds hn hr hrb hp
  have hscale := short_slice_lower_scale hnpos hrpos hp
  let z : ℝ := max 1 a
  have hz1 : 1 ≤ z := le_max_left _ _
  have hza : a ≤ z := le_max_right _ _
  have hzbound : z ≤ 1 + a := max_le (by linarith) (by linarith)
  -- The upper event uses at least unit tail parameter, including the small-a range.
  obtain ⟨Gu, hGu, hGuProb, hGuBound⟩ := hu n r hn hr p hp μ B hB hind j C P hP hPi z (by linarith)
  obtain ⟨Gl, hGl, hGlProb, hGlBound⟩ := hl n r hn hr p hp μ B hB hind j C P hP hPi a ha
  -- Compare the two input exponents with the claimed upper and lower rates.
  have hmin := short_slice_exponent_lower hp1 hz1
  have hzaPow := Real.rpow_le_rpow ha hza (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hcpow : c * a ^ ((3 : ℝ) / 4) ≤ cu *
      min (z ^ ((3 : ℝ) / 2)) (((p.val : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) * z ^ ((3 : ℝ) / 4))
        := by
    exact (mul_le_mul_of_nonneg_left (hzaPow.trans hmin) hc.le).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_trans (Real.rpow_nonneg ha _) (hzaPow.trans
        hmin)))
  have hcexp : Real.exp (-cu * min (z ^ ((3 : ℝ) / 2))
      (((p.val : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) * z ^ ((3 : ℝ) / 4))) ≤
      Real.exp (-c * a ^ ((3 : ℝ) / 4)) := Real.exp_le_exp.mpr (by linarith)
  have hclExp : Real.exp (-cl * a ^ ((3 : ℝ) / 2)) ≤ Real.exp (-c * a ^ ((3 : ℝ) / 2)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right (min_le_right cu cl) (Real.rpow_nonneg ha ((3 : ℝ) / 2))
    linarith
  have hKD : D ≤ K := by dsimp [K]; linarith only [hD, hL, hR, mul_nonneg hH.le (show 0 ≤ Q + 1 by
    linarith)]
  have hKL : L ≤ K := by dsimp [K]; linarith only [hD, hL, hR, mul_nonneg hH.le (show 0 ≤ Q + 1 by
    linarith)]
  refine ⟨Gu, Gl, hGu, hGl, ?_, ?_, ?_, ?_⟩
  · exact hGuProb.trans ((mul_le_mul_of_nonneg_left hcexp hD.le).trans
      (mul_le_mul_of_nonneg_right hKD (Real.exp_pos _).le))
  · intro ω hω t
    -- Add the finite-row correction and the scaled upper fluctuation at every duration.
    have hrz : Q + z ≤ (Q + 1) * (1 + a) := by nlinarith only [hzbound, hQ, ha, mul_nonneg hQ ha]
    have hfirst : n ^ (-(1 : ℝ) / 3) ≤ R * r ^ ((1 : ℝ) / 6) := hmesh.trans hthird
    have hsecond : ((p.val : ℝ) / n) ^ ((1 : ℝ) / 3) * (Q + z) ≤
        H * (Q + 1) * (1 + a) * r ^ ((1 : ℝ) / 6) := by
      have hratio' : ((p.val : ℝ) / n) ^ ((1 : ℝ) / 3) ≤ H * r ^ ((1 : ℝ) / 6) := by
        simpa only [H, R, mul_assoc] using hratio
      have := mul_le_mul hratio' hrz (by linarith : 0 ≤ Q + z)
        (mul_nonneg hH.le hpow0)
      nlinarith only [this]
    have hkr : R + H * (Q + 1) ≤ K := by dsimp [K]; linarith
    have hm := mul_le_mul_of_nonneg_right hkr (mul_nonneg (by linarith : 0 ≤ 1 + a) hpow0)
    have hRr := mul_nonneg (mul_nonneg hR.le ha) hpow0
    have hbound := hGuBound ω hω t
    nlinarith only [hbound, hfirst, hsecond, hm, hRr]
  · exact hGlProb.trans ((mul_le_mul_of_nonneg_left hclExp hL.le).trans
      (mul_le_mul_of_nonneg_right hKL (Real.exp_pos _).le))
  · intro ω hω
    -- Bound the lower deficit at the reference duration by the scaled one-point tail.
    have hsc := hscale.trans hthird
    have hmul := mul_le_mul_of_nonneg_left hsc ha
    have hKR : R ≤ K := by dsimp [K]; linarith only [hD, hL, hR, mul_nonneg hH.le (show 0 ≤ Q + 1 by
      linarith)]
    have hmul2 := mul_le_mul_of_nonneg_right hKR (mul_nonneg (by linarith : 0 ≤ 1 + a) hpow0)
    have hRa := mul_nonneg (mul_nonneg hR.le hpow0) (by norm_num : (0 : ℝ) ≤ 1)
    have hbound := hGlBound ω hω
    nlinarith only [hbound, hmul, hmul2, hRa]

end PathLaws.DL
end
