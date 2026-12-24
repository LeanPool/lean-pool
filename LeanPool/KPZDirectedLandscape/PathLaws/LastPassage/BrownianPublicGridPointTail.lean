/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicGridMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicLongGlobalEstimates

/-! The physical prefix representation of the centered grid readout. -/

@[expose] public section

namespace PathLaws.DL

/-- The row count of the grid prefix, from the grid identities in
`brownianPublicGridReadout`. -/
theorem brownian_public_grid_prefix_rows (b n t s : ℝ) (ℓ k : ℤ)
    (hb : 0 < b) (hn : 1 ≤ n) (hgap : 1 / b ≤ s - t)
    (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s) :
    (((ℓ-k).toNat + 1 : ℕ) : ℝ) = n * (s-t) + 1 := by
  -- The grid identities make the integer row difference nonnegative.
  have hgap0 : 0 < s - t := lt_of_lt_of_le (one_div_pos.mpr hb) hgap
  have hcast : ((ℓ-k : ℤ) : ℝ) = n * (s-t) := by push_cast; rw [hℓ, hk]; ring
  have hnonneg : 0 ≤ ℓ-k := by
    exact_mod_cast (show (0 : ℝ) ≤ ((ℓ-k : ℤ) : ℝ) by rw [hcast]; positivity)
  -- The cast of the natural row count then equals the integer difference.
  have hc : (((ℓ-k).toNat : ℕ) : ℝ) = ((ℓ-k : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  push_cast
  rw [hc, hcast]

/-- The grid readout is the physical prefix at the literal endpoint duration,
by `brownianPublicGridReadout` and `prefixSliceValue`. -/
theorem brownian_public_grid_readout_eq_prefix {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (b n x y t s : ℝ) (ℓ k : ℤ)
    (hb : 0 < b) (hn : 1 ≤ n) (hgap : 1 / b ≤ s - t)
    (hu : s - t ≤ 2 * b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s) (ω : Ω) :
    brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk ω =
      n ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B ⟨(ℓ-k).toNat + 1, by omega⟩ ℓ
          (t + 2 * x * n ^ (-(1 : ℝ) / 3))
          ((s-t) + 2 * (y-x) * n ^ (-(1 : ℝ) / 3)).toNNReal ω -
          Real.sqrt n * ((s-t) + ((s-t) + 2 * (y-x) * n ^ (-(1 : ℝ) / 3)))) := by
  have hord := grid_physical_endpoints_ordered b n x y t s hb hn hgap hu hx hy hscale
  have hd : 0 ≤ (s-t) + 2 * (y-x) * n ^ (-(1 : ℝ) / 3) := by linarith
  -- Rewrite the nonnegative duration as the endpoint difference.
  simp only [brownianPublicGridReadout, prefixSliceValue, Real.coe_toNNReal _ hd]
  congr 2 <;> congr 1 <;> ring_nf


-- Complete the square in the physical shape, including the extra row.
private theorem grid_shape (n H ρ V : ℝ) (hn : 0 < n)
    (hρ : 0 < ρ) (hV : 0 ≤ V) (hρH : ρ = H + 1 / n) :
    n ^ ((1 : ℝ) / 6) *
        (2 * Real.sqrt ((n * ρ) * V) - Real.sqrt n * (H + V)) =
      n ^ (-(1 : ℝ) / 3) -
        n ^ ((2 : ℝ) / 3) * (Real.sqrt V - Real.sqrt ρ) ^ 2 := by
  -- Factor the shape and complete the square at the reference duration.
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hn2 := Real.sq_sqrt hn.le
  have hρ2 := Real.sq_sqrt hρ.le
  have hV2 := Real.sq_sqrt hV
  have hshape : Real.sqrt ((n * ρ) * V) =
      Real.sqrt n * Real.sqrt ρ * Real.sqrt V := by
    rw [Real.sqrt_mul (mul_nonneg hn.le hρ.le), Real.sqrt_mul hn.le]
  have hinv : Real.sqrt n / n = 1 / Real.sqrt n := by
    field_simp
    nlinarith only [hn2]
  have hadj : Real.sqrt n * (1 / n) = 1 / Real.sqrt n := by
    simpa only [mul_one_div] using hinv
  have hmρ := congrArg (fun v : ℝ => Real.sqrt n * v) hρH
  have hmV := congrArg (fun v : ℝ => Real.sqrt n * v) hV2
  have hmR := congrArg (fun v : ℝ => Real.sqrt n * v) hρ2
  have hid : 2 * Real.sqrt ((n * ρ) * V) - Real.sqrt n * (H + V) =
      -Real.sqrt n * (Real.sqrt V - Real.sqrt ρ) ^ 2 + 1 / Real.sqrt n := by
    rw [hshape]
    nlinarith only [hmρ, hmV, hmR, hadj]
  -- Combine the powers of n with the extra-row correction.
  have hnc : n ^ ((1 : ℝ) / 6) * Real.sqrt n = n ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
    norm_num
  have hnadj : n ^ ((1 : ℝ) / 6) * (1 / Real.sqrt n) = n ^ (-(1 : ℝ) / 3) := by
    rw [mul_one_div, Real.sqrt_eq_rpow, ← Real.rpow_sub hn]
    norm_num
  rw [hid]
  nlinarith only [hnc, hnadj]

-- Separate the row scale into a reference-duration power and a ratio.
private theorem grid_fluctuation_scale (n ρ V : ℝ) (hn : 0 < n) (hρ : 0 < ρ) :
    n ^ ((1 : ℝ) / 6) * (Real.sqrt V * (n * ρ) ^ (-(1 : ℝ) / 6)) =
      ρ ^ ((1 : ℝ) / 3) * Real.sqrt (V / ρ) := by
  -- Factor the duration through the positive reference duration.
  have hroot : Real.sqrt V = Real.sqrt ρ * Real.sqrt (V / ρ) := by
    rw [← Real.sqrt_mul hρ.le, mul_div_cancel₀ V hρ.ne']
  -- Cancel the n powers and combine the reference-duration powers.
  have hncan : n ^ ((1 : ℝ) / 6) * n ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hn]; norm_num
  have hρcan : Real.sqrt ρ * ρ ^ (-(1 : ℝ) / 6) = ρ ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hρ]; norm_num
  rw [Real.mul_rpow hn.le hρ.le, hroot]
  calc
    _ = (n ^ ((1 : ℝ) / 6) * n ^ (-(1 : ℝ) / 6)) *
        (Real.sqrt ρ * ρ ^ (-(1 : ℝ) / 6)) * Real.sqrt (V / ρ) := by ring
    _ = _ := by rw [hncan, hρcan, one_mul]


/-- The physical grid duration is positive and uniformly bounded, and the
row count dominates the scale, by `long_slice_anchor_bounds` and the grid identities. -/
theorem brownian_public_grid_duration_bounds (b n x y t s : ℝ) (ℓ k : ℤ)
    (hb : 0 < b) (hn : 1 ≤ n) (hgap : 1 / b ≤ s - t) (hu : s - t ≤ 2 * b)
    (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hsmall : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s) :
    0 < (s-t) + 2 * (y-x) * n ^ (-(1 : ℝ) / 3) ∧
    (s-t) + 2 * (y-x) * n ^ (-(1 : ℝ) / 3) ≤ 2 * b + 1 / (2 * b) ∧
    n / (((ℓ-k).toNat + 1 : ℕ) : ℝ) ≤ b := by
  have hn0 : 0 < n := by linarith
  have ha : 0 ≤ n ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
  -- The displacement bound keeps the physical duration strictly positive.
  have hanchor := long_slice_anchor_bounds b (s-t) x y _ n hb hgap hx hy ha hn0 hsmall
  have hd : y - x ≤ 2 * b := by
    have hh := abs_sub y x
    have hh2 := le_abs_self (y-x)
    linarith
  have hdisp : 2 * (y-x) * n ^ (-(1 : ℝ) / 3) ≤ 1 / (2*b) := by
    have hh := mul_le_mul_of_nonneg_right hd ha
    nlinarith only [hh, hsmall, ha]
  -- The grid row count and the strict-gap bound control the ratio n / rows.
  have hrow : (((ℓ-k).toNat + 1 : ℕ) : ℝ) = n * (s-t) + 1 :=
    brownian_public_grid_prefix_rows b n t s ℓ k hb hn hgap hℓ hk
  have hbh : 1 ≤ b * (s-t) := by
    have hh := mul_le_mul_of_nonneg_left hgap hb.le
    have he : b * (1 / b) = 1 := by field_simp
    linarith
  have hrowpos : 0 < (((ℓ-k).toNat + 1 : ℕ) : ℝ) := by positivity
  refine ⟨lt_of_lt_of_le (by positivity) hanchor.1, by linarith, ?_⟩
  apply (div_le_iff₀ hrowpos).2
  rw [hrow]
  have hh := mul_le_mul_of_nonneg_left hbh hn0.le
  nlinarith only [hh, hb]

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Uniform one-point tails for the centered grid readout, from
`brownian_slice_one_point_tail` and `brownian_public_reference_model_law`. -/
theorem brownian_public_grid_point_tail (b : ℝ) (hb : 0 < b) :
    ∃ C₀ C₁ K c : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < K ∧ 0 < c ∧
    ∀ (n x y t s : ℝ) (ℓ k : ℤ) (hn : 1 ≤ n)
      (hgap : 1 / b ≤ s - t) (hu : s - t ≤ 2 * b)
      (hx : |x| ≤ b) (hy : |y| ≤ b)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
      (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ m : ℝ, 0 ≤ m →
        μ.real {ω | C₀ + C₁ * m <
          |brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk ω|} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_slice_one_point_tail
  let D := 2 * b * (4 * b + 1) ^ 2
  let C := (2 + 2 * b) * (1 + b * (2 * b + 1 / (2 * b)))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1 + D, C, K, c, by positivity, hC, hK, hc, ?_⟩
  intro n x y t s ℓ k hn hgap hu hx hy hsmall hℓ hk Ω _ μ _ B hB hind m hm
  let H := s - t
  let ρ := H + 1 / n
  let V := H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
  let p : ℕ+ := ⟨(ℓ-k).toNat + 1, by omega⟩
  have hn0 : 0 < n := by linarith
  have hρ : 0 < ρ := by
    dsimp [ρ, H]
    have hh : 0 < s - t := lt_of_lt_of_le (by positivity) hgap
    positivity
  have hV : 0 < V := by
    have hh := long_slice_anchor_bounds b H x y _ n hb hgap hx hy
      (Real.rpow_nonneg hn0.le _) hn0 hsmall
    dsimp [V]
    exact lt_of_lt_of_le (by positivity) hh.1
  have hp : (p.val : ℝ) = n * ρ := by
    dsimp [p, ρ, H]
    rw [brownian_public_grid_prefix_rows b n t s ℓ k hb hn hgap hℓ hk]
    field_simp
  have hVcoe : ((V.toNNReal : ℝ≥0) : ℝ) = V := Real.coe_toNNReal V hV.le
  -- Bound the physical fluctuation scale and the centered shape uniformly.
  have hsc := long_slice_uniform_scales b H x y n hb hn hgap hu hx hy hsmall
  have hfac : n ^ ((1 : ℝ) / 6) *
      (Real.sqrt V * (p.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤ C := by
    rw [hp, grid_fluctuation_scale n ρ V hn0 hρ]
    exact mul_le_mul hsc.1 hsc.2 (Real.sqrt_nonneg _) (by positivity)
  have hpen := long_slice_anchor_penalty b H x y n hb hn hgap hx hy hsmall
  have hpow : n ^ (-(1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hshape : |n ^ ((1 : ℝ) / 6) *
      (2 * Real.sqrt ((p.val : ℝ) * V) - Real.sqrt n * (H + V))| ≤ 1 + D := by
    rw [hp, grid_shape n H ρ V hn0 hρ hV.le rfl]
    apply abs_le.mpr
    have hpen0 : 0 ≤ n ^ ((2 : ℝ) / 3) * (Real.sqrt V - Real.sqrt ρ) ^ 2 := by positivity
    have hpow0 : 0 ≤ n ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
    constructor <;> dsimp [D, V, ρ] at * <;> linarith
  -- Supply the finite reference law and apply the physical prefix tail.
  obtain ⟨P, hP0, hP, hPi⟩ := brownian_public_reference_model_law μ B hB hind p.val
  let : IsProbabilityMeasure P := hP0
  have hextra : ∀ i : Fin p.val, ℓ + 1 ≠ ℓ - (i.val : ℤ) := by
    intro i
    have hi := Int.natCast_nonneg i.val
    omega
  obtain ⟨_, hmass⟩ := (htail p V.toNNReal (by exact_mod_cast (Real.toNNReal_pos.mpr hV))
    μ B hB hind ℓ 0 (ℓ + 1) (t + 2 * x * n ^ (-(1 : ℝ) / 3)) 0 P hP hPi m hm).1 hextra
  rw [hVcoe] at hmass
  -- A strict grid exceedance forces the accepted non-strict prefix event.
  apply (measureReal_mono (μ := μ) ?_ (measure_ne_top μ _)).trans hmass
  intro ω hω
  by_contra hnot
  have herr : |n ^ ((1 : ℝ) / 6) *
      (prefixSliceValue B p ℓ (t + 2 * x * n ^ (-(1 : ℝ) / 3)) V.toNNReal ω -
        2 * Real.sqrt ((p.val : ℝ) * V))| ≤ C * m := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn0.le _)]
    have hh : |prefixSliceValue B p ℓ (t + 2 * x * n ^ (-(1 : ℝ) / 3)) V.toNNReal ω -
        2 * Real.sqrt ((p.val : ℝ) * V)| ≤
        m * (Real.sqrt V * (p.val : ℝ) ^ (-(1 : ℝ) / 6)) := le_of_lt (lt_of_not_ge hnot)
    calc
      _ ≤ n ^ ((1 : ℝ) / 6) * (m * (Real.sqrt V * (p.val : ℝ) ^ (-(1 : ℝ) / 6))) :=
        mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hn0.le _)
      _ = m * (n ^ ((1 : ℝ) / 6) * (Real.sqrt V * (p.val : ℝ) ^ (-(1 : ℝ) / 6))) := by ring
      _ ≤ C * m := by nlinarith [mul_le_mul_of_nonneg_left hfac hm]
  have hsum := abs_add_le
    (n ^ ((1 : ℝ) / 6) * (prefixSliceValue B p ℓ
      (t + 2 * x * n ^ (-(1 : ℝ) / 3)) V.toNNReal ω - 2 * Real.sqrt ((p.val : ℝ) * V)))
    (n ^ ((1 : ℝ) / 6) * (2 * Real.sqrt ((p.val : ℝ) * V) - Real.sqrt n * (H + V)))
  change 1 + D + C * m < |brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hsmall hℓ
    hk ω| at hω
  rw [brownian_public_grid_readout_eq_prefix B b n x y t s ℓ k hb hn hgap hu hx hy hsmall hℓ hk ω]
    at hω
  change 1 + D + C * m < |n ^ ((1 : ℝ) / 6) * (prefixSliceValue B p ℓ
    (t + 2 * x * n ^ (-(1 : ℝ) / 3)) V.toNNReal ω - Real.sqrt n * (H + V))| at hω
  have heq : n ^ ((1 : ℝ) / 6) * (prefixSliceValue B p ℓ
      (t + 2 * x * n ^ (-(1 : ℝ) / 3)) V.toNNReal ω - 2 * Real.sqrt ((p.val : ℝ) * V)) +
    n ^ ((1 : ℝ) / 6) * (2 * Real.sqrt ((p.val : ℝ) * V) - Real.sqrt n * (H + V)) =
    n ^ ((1 : ℝ) / 6) * (prefixSliceValue B p ℓ
      (t + 2 * x * n ^ (-(1 : ℝ) / 3)) V.toNNReal ω - Real.sqrt n * (H + V)) := by ring
  rw [heq] at hsum
  linarith

end PathLaws.DL
