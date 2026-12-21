/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceDeficit

/-! Deterministic normalization of adjacent Brownian slices. -/

@[expose] public section

namespace PathLaws.DL

/-- The row fractions satisfy the guards in the localization calculation of
`runs/DL-PUBLIC-SLICE-447/spec.md`, for `brownian_slice_normalized_barrier_sum`. -/
theorem brownian_slice_row_guards (p q : ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    1 ≤ p + q ∧ 0 < p / (p + q) ∧ p / (p + q) < 1 ∧
      1 ≤ (p + q) * min (p / (p + q)) (1 - p / (p + q)) := by
  -- The total row count is positive, so division preserves the comparisons.
  have hn : 0 < p + q := by linarith
  have hθ : 0 < p / (p + q) := div_pos (by linarith) hn
  have hθ1 : p / (p + q) < 1 := (div_lt_one hn).2 (by linarith)
  -- Multiplying each fraction by the total recovers the corresponding count.
  have hl : (p + q) * (p / (p + q)) = p := by field_simp
  have hr : (p + q) * (1 - p / (p + q)) = q := by field_simp; ring
  refine ⟨by linarith, hθ, hθ1, ?_⟩
  rw [min_def]
  split_ifs <;> first | rw [hl] | rw [hr]
  all_goals assumption

 /-- The square-root shape identity from the localization calculation in
`runs/DL-PUBLIC-SLICE-447/spec.md`, accompanying
`brownian_slice_normalized_barrier_sum`. -/
theorem brownian_slice_shape_identity (θ v : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    2 * (Real.sqrt θ * Real.sqrt v +
      Real.sqrt (1 - θ) * Real.sqrt (1 - v) - 1) =
      -((Real.sqrt v - Real.sqrt θ) ^ 2 +
        (Real.sqrt (1 - v) - Real.sqrt (1 - θ)) ^ 2) := by
  -- Expand the squared differences and use the four square-root identities.
  have h₁ := Real.sq_sqrt hθ.1
  have h₂ := Real.sq_sqrt (show 0 ≤ 1 - θ by linarith [hθ.2])
  have h₃ := Real.sq_sqrt hv.1
  have h₄ := Real.sq_sqrt (show 0 ≤ 1 - v by linarith [hv.2])
  nlinarith only [h₁, h₂, h₃, h₄]

 /-- The fluctuation-scale identity in the localization calculation of
`runs/DL-PUBLIC-SLICE-447/spec.md`, for
`brownian_slice_normalized_barrier_sum`. -/
theorem brownian_slice_fluctuation_scale (N β : ℝ) (hN : 0 < N) (hβ : 0 < β) :
    N ^ ((1 : ℝ) / 6) * (N * β) ^ (-(1 : ℝ) / 6) * Real.sqrt β =
      β ^ ((1 : ℝ) / 3) := by
  -- Split the product power and cancel the two powers of the total count.
  rw [Real.mul_rpow hN.le hβ.le]
  have hcancel : N ^ ((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hN]
    norm_num
  -- The remaining exponents are one half minus one sixth.
  have hβpow : β ^ (-(1 : ℝ) / 6) * Real.sqrt β = β ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hβ]
    congr 1; norm_num
  calc
    _ = (N ^ ((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6)) *
        (β ^ (-(1 : ℝ) / 6) * Real.sqrt β) := by ring
    _ = _ := by rw [hcancel, hβpow, one_mul]

 /-- A physical fluctuation at duration `D * u` has the normalized coefficient
in `brownian_slice_normalized_barrier_sum` (localization calculation in
`runs/DL-PUBLIC-SLICE-447/spec.md`). -/
theorem brownian_slice_physical_fluctuation (N β D u : ℝ)
    (hN : 0 < N) (hβ : 0 < β) (hD : 0 < D) :
    (N ^ ((1 : ℝ) / 6) / Real.sqrt D) *
        (Real.sqrt (D * u) * (N * β) ^ (-(1 : ℝ) / 6)) =
      β ^ ((1 : ℝ) / 3) * Real.sqrt (u / β) := by
  -- Split the duration and express its square root relative to the reference.
  have hsD : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsβ : Real.sqrt β * Real.sqrt (u / β) = Real.sqrt u := by
    rw [← Real.sqrt_mul hβ.le, mul_div_cancel₀ _ hβ.ne']
  rw [Real.sqrt_mul hD.le]
  calc
    _ = (N ^ ((1 : ℝ) / 6) * (N * β) ^ (-(1 : ℝ) / 6) *
        Real.sqrt β) * Real.sqrt (u / β) := by
      rw [← hsβ]
      field_simp
    _ = _ := by rw [brownian_slice_fluctuation_scale N β hN hβ]

 /-- Each reference-time allowance in the localization calculation of
`runs/DL-PUBLIC-SLICE-447/spec.md` is bounded by the common level used by
`brownian_slice_normalized_barrier_sum`. -/
theorem brownian_slice_anchor_allowance (N β D m : ℝ)
    (hN : 0 < N) (hβ : 0 < β) (hβ1 : β ≤ 1) (hD : 0 < D) (hm : 0 ≤ m) :
    (N ^ ((1 : ℝ) / 6) / Real.sqrt D) *
        (Real.sqrt (D * β) * (N * β) ^ (-(1 : ℝ) / 6) * m) ≤ m := by
  -- At the reference point the ratio is one, leaving a fractional power.
  have hs := brownian_slice_physical_fluctuation N β D β hN hβ hD
  rw [div_self hβ.ne', Real.sqrt_one, mul_one] at hs
  have hp : β ^ ((1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one hβ.le hβ1 (by norm_num)
  have hb := mul_le_mul_of_nonneg_right hp hm
  rw [one_mul] at hb
  rw [← mul_assoc, hs]
  exact hb

 /-- The physical square-root shape has the common `N ^ (2 / 3)` scale in
the localization calculation of `runs/DL-PUBLIC-SLICE-447/spec.md`, paired
with `brownian_slice_normalized_barrier_sum`. -/
theorem brownian_slice_physical_shape (N β D u : ℝ)
    (hN : 0 < N) (hβ : 0 ≤ β) (hD : 0 < D) :
    (N ^ ((1 : ℝ) / 6) / Real.sqrt D) * Real.sqrt ((N * β) * (D * u)) =
      N ^ ((2 : ℝ) / 3) * (Real.sqrt β * Real.sqrt u) := by
  -- Factor the physical square root into total scale and reference fractions.
  have hsD : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsN : N ^ ((1 : ℝ) / 6) * Real.sqrt N = N ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]
    congr 1; norm_num
  rw [Real.sqrt_mul (mul_nonneg hN.le hβ), Real.sqrt_mul hN.le,
    Real.sqrt_mul hD.le]
  -- Cancel the positive duration scale and combine the powers of N.
  calc
    _ = (N ^ ((1 : ℝ) / 6) * Real.sqrt N) *
        (Real.sqrt β * Real.sqrt u) := by field_simp
    _ = _ := by rw [hsN]

 /-- The physical lower bound at one reference duration gives its normalized
anchor bound in `runs/DL-PUBLIC-SLICE-447/spec.md`, for the reference fractions
of `brownian_slice_normalized_barrier_sum`. -/
theorem brownian_slice_anchor_lower (N β D m : ℝ) (h : NNReal → ℝ)
    (hN : 0 < N) (hβ : 0 < β) (hβ1 : β ≤ 1) (hD : 0 < D) (hm : 0 ≤ m)
    (hanchor : h (D * β).toNNReal ≥
      2 * Real.sqrt ((N * β) * (D * β)) -
        Real.sqrt (D * β) * (N * β) ^ (-(1 : ℝ) / 6) * m) :
    2 * N ^ ((2 : ℝ) / 3) * β - m ≤
      (N ^ ((1 : ℝ) / 6) / Real.sqrt D) * h (D * β).toNNReal := by
  -- Scale the given lower bound by the positive common factor.
  have hf : 0 ≤ N ^ ((1 : ℝ) / 6) / Real.sqrt D :=
    div_nonneg (Real.rpow_nonneg hN.le _) (Real.sqrt_nonneg D)
  have hh := mul_le_mul_of_nonneg_left hanchor hf
  have hs := brownian_slice_physical_shape N β D β hN hβ.le hD
  have ha := brownian_slice_anchor_allowance N β D m hN hβ hβ1 hD hm
  -- The reference shape simplifies using the square of its square root.
  have hsq := Real.sq_sqrt hβ.le
  rw [← pow_two, hsq] at hs
  have hh' : 2 * ((N ^ ((1 : ℝ) / 6) / Real.sqrt D) *
      Real.sqrt ((N * β) * (D * β))) -
      (N ^ ((1 : ℝ) / 6) / Real.sqrt D) *
        (Real.sqrt (D * β) * (N * β) ^ (-(1 : ℝ) / 6) * m) ≤
      (N ^ ((1 : ℝ) / 6) / Real.sqrt D) * h (D * β).toNNReal := by
    nlinarith only [hh]
  linarith only [hh', hs, ha]

 /-- A positive physical duration gives the exact normalized barrier term in
`brownian_slice_normalized_barrier_sum`, as in the localization calculation of
`runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_slice_upper_positive (N β D u b m : ℝ) (h : NNReal → ℝ)
    (hN : 0 < N) (hβ : 0 < β) (hD : 0 < D) (hu : 0 < u)
    (hupper : ∀ t : NNReal, 0 < t →
      h t ≤ 2 * Real.sqrt ((N * β) * (t : ℝ)) +
        Real.sqrt (t : ℝ) * (N * β) ^ (-(1 : ℝ) / 6) *
          (m + b * (Real.log (1 + (N * β) ^ ((1 : ℝ) / 3) *
            |Real.log ((t : ℝ) / (D * β))|)) ^ ((2 : ℝ) / 3))) :
    (N ^ ((1 : ℝ) / 6) / Real.sqrt D) * h (D * u).toNNReal ≤
      2 * N ^ ((2 : ℝ) / 3) * (Real.sqrt β * Real.sqrt u) +
        β ^ ((1 : ℝ) / 3) * Real.sqrt (u / β) *
          (m + b * (Real.log (1 + (N * β) ^ ((1 : ℝ) / 3) *
            |Real.log (u / β)|)) ^ ((2 : ℝ) / 3)) := by
  -- Apply the literal physical bound at the positive rescaled duration.
  have hdu : 0 < D * u := mul_pos hD hu
  have ht : 0 < (D * u).toNNReal := Real.toNNReal_pos.mpr hdu
  have hc : (((D * u).toNNReal : NNReal) : ℝ) = D * u := Real.coe_toNNReal _ hdu.le
  have hh := hupper (D * u).toNNReal ht
  rw [hc] at hh
  have hratio : D * u / (D * β) = u / β := by field_simp
  rw [hratio] at hh
  have hf : 0 ≤ N ^ ((1 : ℝ) / 6) / Real.sqrt D :=
    div_nonneg (Real.rpow_nonneg hN.le _) (Real.sqrt_nonneg D)
  have hb := mul_le_mul_of_nonneg_left hh hf
  have hs := brownian_slice_physical_shape N β D u hN hβ.le hD
  have hr := brownian_slice_physical_fluctuation N β D u hN hβ hD
  -- Substitute the shape and fluctuation identities into the scaled bound.
  rw [mul_add] at hb
  have hr' := congrArg (fun x : ℝ => x * (m + b *
    (Real.log (1 + (N * β) ^ ((1 : ℝ) / 3) *
      |Real.log (u / β)|)) ^ ((2 : ℝ) / 3))) hr
  nlinarith only [hb, hs, hr']

 /-- The physical upper bound extends to zero duration using the zero-start
condition, with exactly the endpoint convention of
`brownian_slice_normalized_barrier_sum` (`runs/DL-PUBLIC-SLICE-447/spec.md`). -/
theorem brownian_slice_upper (N β D u b m : ℝ) (h : NNReal → ℝ)
    (hN : 0 < N) (hβ : 0 < β) (hD : 0 < D) (hu : 0 ≤ u) (hzero : h 0 = 0)
    (hupper : ∀ t : NNReal, 0 < t →
      h t ≤ 2 * Real.sqrt ((N * β) * (t : ℝ)) +
        Real.sqrt (t : ℝ) * (N * β) ^ (-(1 : ℝ) / 6) *
          (m + b * (Real.log (1 + (N * β) ^ ((1 : ℝ) / 3) *
            |Real.log ((t : ℝ) / (D * β))|)) ^ ((2 : ℝ) / 3))) :
    (N ^ ((1 : ℝ) / 6) / Real.sqrt D) * h (D * u).toNNReal ≤
      2 * N ^ ((2 : ℝ) / 3) * (Real.sqrt β * Real.sqrt u) +
        (if u = 0 then 0 else β ^ ((1 : ℝ) / 3) * Real.sqrt (u / β) *
          (m + b * (Real.log (1 + (N * β) ^ ((1 : ℝ) / 3) *
            |Real.log (u / β)|)) ^ ((2 : ℝ) / 3))) := by
  -- Zero-start supplies the endpoint; positive times use the literal barrier.
  by_cases hz : u = 0
  · subst u
    simp only [mul_zero, Real.toNNReal_zero, hzero, Real.sqrt_zero,
      ite_true, add_zero, le_refl]
  · rw [ite_eq_right hz]
    exact brownian_slice_upper_positive N β D u b m h hN hβ hD
      (lt_of_le_of_ne hu (Ne.symm hz)) hupper

 /-- The sum of the two normalized shape differences is the negative deficit
in `runs/DL-PUBLIC-SLICE-447/spec.md`, accompanying
`brownian_slice_normalized_barrier_sum`. -/
theorem brownian_slice_normalized_shape (N θ v : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    2 * N ^ ((2 : ℝ) / 3) * (Real.sqrt θ * Real.sqrt v) +
      2 * N ^ ((2 : ℝ) / 3) * (Real.sqrt (1 - θ) * Real.sqrt (1 - v)) -
      (2 * N ^ ((2 : ℝ) / 3) * θ + 2 * N ^ ((2 : ℝ) / 3) * (1 - θ)) =
      -N ^ ((2 : ℝ) / 3) * ((Real.sqrt v - Real.sqrt θ) ^ 2 +
        (Real.sqrt (1 - v) - Real.sqrt (1 - θ)) ^ 2) := by
  -- Multiply the square-root identity by the common shape scale.
  have hs := brownian_slice_shape_identity θ v hθ hv
  have hm := congrArg (fun x : ℝ => N ^ ((2 : ℝ) / 3) * x) hs
  nlinarith only [hm]

/-- The deterministic physical-to-common normalization in the localization
calculation of `runs/DL-PUBLIC-SLICE-447/spec.md`, with the exact endpoint
terms of `brownian_slice_normalized_barrier_sum`. -/
theorem brownian_slice_normalization (p q D b m : ℝ) (f g : NNReal → ℝ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hD : 0 < D) (_hb : 0 ≤ b) (hm : 1 ≤ m)
    (hphysical : ∀ (k β : ℝ) (h : NNReal → ℝ),
      ((k = p ∧ β = p / (p + q) ∧ h = f) ∨
       (k = q ∧ β = 1 - p / (p + q) ∧ h = g)) →
      let T := (D * β).toNNReal
      h 0 = 0 ∧
      h T ≥ 2 * Real.sqrt (k * (T : ℝ)) -
        Real.sqrt (T : ℝ) * k ^ (-(1 : ℝ) / 6) * m ∧
      ∀ t : NNReal, 0 < t →
        h t ≤ 2 * Real.sqrt (k * (t : ℝ)) +
          Real.sqrt (t : ℝ) * k ^ (-(1 : ℝ) / 6) *
            (m + b * (Real.log (1 + k ^ ((1 : ℝ) / 3) *
              |Real.log ((t : ℝ) / (T : ℝ))|)) ^ ((2 : ℝ) / 3)))
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    let N := p + q
    let θ := p / N
    let R := fun β u : ℝ => if u = 0 then 0 else
      β ^ ((1 : ℝ) / 3) * Real.sqrt (u / β) *
        (m + b * (Real.log (1 + (N * β) ^ ((1 : ℝ) / 3) *
          |Real.log (u / β)|)) ^ ((2 : ℝ) / 3))
    (N ^ ((1 : ℝ) / 6) / Real.sqrt D) *
      ((f (D.toNNReal * v.toNNReal) + g (D.toNNReal * (1 - v).toNNReal)) -
       (f (D.toNNReal * θ.toNNReal) + g (D.toNNReal * (1 - θ).toNNReal))) ≤
      R θ v + R (1 - θ) (1 - v) + 2 * m -
        N ^ ((2 : ℝ) / 3) * ((Real.sqrt v - Real.sqrt θ) ^ 2 +
          (Real.sqrt (1 - v) - Real.sqrt (1 - θ)) ^ 2) := by
  let N := p + q
  let θ := p / N
  have hN : 0 < N := by dsimp [N]; linarith
  have hθ : 0 < θ := div_pos (by linarith) hN
  have hθ1 : θ < 1 := (div_lt_one hN).2 (by dsimp [N]; linarith)
  have hp' : N * θ = p := by dsimp [θ]; field_simp
  have hq' : N * (1 - θ) = q := by dsimp [θ, N]; field_simp; ring
  have hθset : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.le, hθ1.le⟩
  have h1θ : 0 < 1 - θ := by linarith
  have h1θ1 : 1 - θ ≤ 1 := by linarith
  have h1v : 0 ≤ 1 - v := by linarith [hv.2]
  -- Instantiate the two literal physical bounds at their own row counts.
  obtain ⟨hf0, hfa, hfu⟩ := hphysical p θ f (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨hg0, hga, hgu⟩ := hphysical q (1 - θ) g (Or.inr ⟨rfl, rfl, rfl⟩)
  rw [Real.coe_toNNReal _ (mul_nonneg hD.le hθ.le)] at hfa hfu
  rw [Real.coe_toNNReal _ (mul_nonneg hD.le h1θ.le)] at hga hgu
  rw [← hp'] at hfa hfu
  rw [← hq'] at hga hgu
  -- Apply the one-slice upper and anchor bounds, including both endpoints.
  have hfu' := brownian_slice_upper N θ D v b m f hN hθ hD hv.1 hf0 hfu
  have hgu' := brownian_slice_upper N (1 - θ) D (1 - v) b m g hN h1θ hD h1v hg0 hgu
  have hfa' := brownian_slice_anchor_lower N θ D m f hN hθ hθ1.le hD (by linarith) hfa
  have hga' := brownian_slice_anchor_lower N (1 - θ) D m g hN h1θ h1θ1 hD (by linarith) hga
  have hs := brownian_slice_normalized_shape N θ v hθset hv
  -- Convert products of nonnegative durations to their real products.
  have htime (u : ℝ) (hu : 0 ≤ u) : D.toNNReal * u.toNNReal = (D * u).toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ hD.le, Real.coe_toNNReal _ hu,
      Real.coe_toNNReal _ (mul_nonneg hD.le hu)]
  dsimp only
  rw [htime v hv.1, htime (1 - v) h1v, htime θ hθ.le,
    htime (1 - θ) h1θ.le]
  -- Sum the two slice estimates and insert the exact shape identity.
  dsimp [N, θ] at hfu' hgu' hfa' hga' hs ⊢
  nlinarith only [hfu', hgu', hfa', hga', hs]

end PathLaws.DL
end
