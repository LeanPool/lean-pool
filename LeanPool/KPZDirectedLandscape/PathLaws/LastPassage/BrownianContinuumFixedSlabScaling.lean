/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicContinuumFloor
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleRateDilation

/-! # Brownian continuum fixed slab scaling -/

@[expose] public section

open Filter
open scoped Topology

namespace PathLaws.DL

/-- The deterministic center correction vanishes at natural scales, by
`brownian_floor_center_bound` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_center_error_tendsto (t s : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 3) *
      (((⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n) - (s - t)))
      atTop (𝓝 0) := by
  -- The negative one-third power bounds the absolute floor correction.
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hn
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hp
  filter_upwards [hn.eventually_gt_atTop 0] with n hnpos
  simpa only [Real.dist_eq, sub_zero] using brownian_floor_center_bound (n : ℝ) t s hnpos

/-- Every sublinear power of the floored time-gap error vanishes, by
`brownian_floor_time_error` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_scaled_gap_error_tendsto (t s a : ℝ) (ha : a < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a *
      (((⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n) - (s - t)))
      atTop (𝓝 0) := by
  -- The floor error is bounded by one mesh; a sublinear power times a mesh vanishes.
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (a - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 1 - a by linarith)).comp hn
    have he : -(1 - a) = a - 1 := by ring
    simpa only [Function.comp_def, he] using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hp
  filter_upwards [hn.eventually_gt_atTop 0] with n hnpos
  obtain ⟨ht0, ht1⟩ := brownian_floor_time_error (n : ℝ) t hnpos
  obtain ⟨hs0, hs1⟩ := brownian_floor_time_error (n : ℝ) s hnpos
  have he : |((⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n) - (s - t)| ≤ 1 / n := by
    apply abs_le.mpr
    constructor <;> linarith
  have hnonneg : 0 ≤ (n : ℝ) ^ a := Real.rpow_nonneg hnpos.le _
  have hbound := mul_le_mul_of_nonneg_left he hnonneg
  have hpow : (n : ℝ) ^ a * (1 / n) = (n : ℝ) ^ (a - 1) := by
    rw [Real.rpow_sub hnpos, Real.rpow_one]
    ring
  simpa only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hnonneg, hpow] using hbound

/-- The floored slab length tends to the physical time gap, by
`brownian_fixed_slab_scaled_gap_error_tendsto` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_length_tendsto (t s : ℝ) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n)
      atTop (𝓝 (s - t)) := by
  -- Add back the fixed physical gap to the vanishing floor error.
  have h := brownian_fixed_slab_scaled_gap_error_tendsto t s 0 (by norm_num)
  simpa only [Real.rpow_zero, one_mul, sub_add_cancel, zero_add] using h.add_const (s - t)

/-- The floored slab length is eventually bounded below by half the positive
physical gap, by `brownian_fixed_slab_length_tendsto` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_length_eventually_pos (t s : ℝ) (hts : t < s) :
    ∀ᶠ n : ℕ in atTop, (s - t) / 2 ≤
      (⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n := by
  -- A convergent sequence eventually lies above any strict lower bound on its limit.
  have hgap : (s - t) / 2 < s - t := by linarith
  exact ((brownian_fixed_slab_length_tendsto t s).eventually (eventually_gt_nhds hgap)).mono
    (fun _ h => h.le)

/-- The integer floor gap is eventually positive, by
`brownian_fixed_slab_length_eventually_pos` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_rows_eventually_pos (t s : ℝ) (hts : t < s) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ := by
  -- A positive quotient has a positive integer numerator.
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [brownian_fixed_slab_length_eventually_pos t s hts,
    hn.eventually_gt_atTop 0] with n hL hnpos
  have hp : 0 < (⌊(n : ℝ) * s⌋ : ℝ) - (⌊(n : ℝ) * t⌋ : ℝ) := by
    have hg : 0 < (s - t) / 2 := by linarith
    have hquot : 0 < ((⌊(n : ℝ) * s⌋ : ℝ) - (⌊(n : ℝ) * t⌋ : ℝ)) / n := by
      rw [sub_div]
      linarith
    exact (div_pos_iff_of_pos_right hnpos).mp hquot
  have hi : (0 : ℤ) < ⌊(n : ℝ) * s⌋ - ⌊(n : ℝ) * t⌋ := by exact_mod_cast hp
  have hi' : 1 ≤ ⌊(n : ℝ) * s⌋ - ⌊(n : ℝ) * t⌋ := by omega
  simpa only [mul_comm s (n : ℝ), mul_comm t (n : ℝ)] using hi'

/-- The transformed initial spatial coordinate converges, by
`brownian_fixed_slab_length_tendsto` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_initial_tendsto (x t s : ℝ) (hts : t < s) :
    Tendsto (fun n : ℕ => x *
      ((⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n) ^ (-(2 : ℝ) / 3))
      atTop (𝓝 (x * (s - t) ^ (-(2 : ℝ) / 3))) := by
  -- Continuity of the negative power applies at the positive limiting gap.
  have hp : 0 < s - t := sub_pos.mpr hts
  exact ((brownian_fixed_slab_length_tendsto t s).rpow_const
    (p := -(2 : ℝ) / 3) (Or.inl (ne_of_gt hp))).const_mul x

/-- The terminal spatial displacement caused by the floor gap vanishes, by
`brownian_fixed_slab_scaled_gap_error_tendsto` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_terminal_shift_tendsto (t s : ℝ) (hts : t < s) :
    Tendsto (fun n : ℕ =>
      ((s - t) - ((⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n)) *
        (n : ℝ) ^ ((1 : ℝ) / 3) *
        ((⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n) ^ (-(2 : ℝ) / 3) / 2)
      atTop (𝓝 0) := by
  -- The floor error times n to the one-third vanishes.
  have he := brownian_fixed_slab_scaled_gap_error_tendsto t s ((1 : ℝ) / 3) (by norm_num)
  have he' : Tendsto (fun n : ℕ =>
      ((s - t) - ((⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n)) *
        (n : ℝ) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    convert he.neg using 1
    · funext n; ring
    · simp only [neg_zero]
  -- The remaining power converges at the positive physical gap.
  have hp : 0 < s - t := sub_pos.mpr hts
  have hl := (brownian_fixed_slab_length_tendsto t s).rpow_const
    (p := -(2 : ℝ) / 3) (Or.inl (ne_of_gt hp))
  simpa only [zero_mul, zero_div] using (he'.mul hl).div_const 2

/-- The literal integer-gap spatial correction has the floor-error form, by
`Real.mul_rpow` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_shift_identity (n L H : ℝ) (hn : 0 < n) (hL : 0 < L) :
    (H / L - 1) * (n * L) ^ ((1 : ℝ) / 3) / 2 =
      (H - L) * n ^ ((1 : ℝ) / 3) * L ^ (-(2 : ℝ) / 3) / 2 := by
  -- Separate the integer gap into the original scale and the slab length.
  rw [Real.mul_rpow hn.le hL.le]
  have hp : L ^ ((1 : ℝ) / 3) / L = L ^ (-(2 : ℝ) / 3) := by
    nth_rw 2 [← Real.rpow_one L]
    rw [← Real.rpow_sub hL]
    congr 1
    norm_num
  rw [← hp]
  field_simp

/-- The fluctuation normalization scales by the one-third power of the slab
length, by `Real.rpow_add` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_normalization (n L : ℝ) (hn : 0 < n) (hL : 0 < L) :
    Real.sqrt L * (n * L) ^ (-(1 : ℝ) / 6) * n ^ ((1 : ℝ) / 6) =
      L ^ ((1 : ℝ) / 3) := by
  -- Cancel the n powers and add the remaining powers of L.
  rw [Real.sqrt_eq_rpow, Real.mul_rpow hn.le hL.le]
  have hn' : n ^ (-(1 : ℝ) / 6) * n ^ ((1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hn]
    norm_num
  have hL' : L ^ ((1 : ℝ) / 2) * L ^ (-(1 : ℝ) / 6) = L ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hL]
    congr 1
    norm_num
  calc
    _ = (n ^ (-(1 : ℝ) / 6) * n ^ ((1 : ℝ) / 6)) *
        (L ^ ((1 : ℝ) / 2) * L ^ (-(1 : ℝ) / 6)) := by ring
    _ = _ := by rw [hn', hL', one_mul]

/-- The literal terminal transformed coordinate converges, by
`brownian_fixed_slab_shift_identity` and `brownian_fixed_slab_terminal_shift_tendsto`
(DOV `E:last-pass`). -/
theorem brownian_fixed_slab_terminal_tendsto (y t s : ℝ) (hts : t < s) :
    Tendsto (fun n : ℕ =>
      y * ((⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n) ^ (-(2 : ℝ) / 3) +
      ((s - t) / ((⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n) - 1) *
        ((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ) : ℝ) ^ ((1 : ℝ) / 3) / 2)
      atTop (𝓝 (y * (s - t) ^ (-(2 : ℝ) / 3))) := by
  -- The coordinate and the rewritten correction have the required limits.
  have hlimit := (brownian_fixed_slab_initial_tendsto y t s hts).add
    (brownian_fixed_slab_terminal_shift_tendsto t s hts)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply Tendsto.congr' _ (by simpa only [add_zero] using hlimit)
  -- Eventually n and the slab length are positive and d = nL.
  filter_upwards [hn.eventually_gt_atTop 0,
    brownian_fixed_slab_length_eventually_pos t s hts] with n hnpos hbound
  have hL : 0 < (⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n := by
    have hgap : 0 < (s - t) / 2 := by linarith
    linarith
  have hd : ((⌊s * (n : ℝ)⌋ - ⌊t * (n : ℝ)⌋ : ℤ) : ℝ) =
      (n : ℝ) * ((⌊(n : ℝ) * s⌋ : ℝ) / n - (⌊(n : ℝ) * t⌋ : ℝ) / n) := by
    push_cast
    rw [mul_comm s (n : ℝ), mul_comm t (n : ℝ)]
    field_simp
  rw [hd, brownian_fixed_slab_shift_identity _ _ _ hnpos hL]

/-- Positive affine changes of horizontal coordinate preserve last passage up to
the vertical scale, by `lastPassage_translate_rows` and
`lastPassage_dilate_of_profiles` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_lastPassage_affine {k : ℕ}
    (f g : RowProfiles k) (t L a b q : ℝ) (hL : 0 < L) (hq : 0 < q)
    (hab : a ≤ b) (c : Fin (k + 1) → ℝ)
    (hg : ∀ i u, g i u = f i (t + L * u) / q - c i) :
    lastPassage f ⟨(t + L * a, t + L * b), by nlinarith⟩ =
      q * lastPassage g ⟨(a, b), hab⟩ := by
  -- Translate both intervals to zero, retaining all rows.
  let F : RowProfiles k := fun i => ⟨fun u => f i (t + L * a + u) - f i (t + L * a),
    ((f i).continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩
  let G : RowProfiles k := fun i => ⟨fun u => g i (a + u) - g i a,
    ((g i).continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩
  have horder : t + L * a ≤ t + L * b := by nlinarith
  have hf := lastPassage_translate_rows f F (t + L * a) (t + L * b) horder
    (fun i => f i (t + L * a)) (by intro i u hu; rfl)
  have hgshift := lastPassage_translate_rows g G a b hab (fun i => g i a)
    (by intro i u hu; rfl)
  -- The translated profiles differ exactly by dilation and the factor q.
  have hprofile : ∀ i u, 0 ≤ u → G i u = F i (L * u) / q := by
    intro i u hu
    change g i (a + u) - g i a =
      (f i (t + L * a + L * u) - f i (t + L * a)) / q
    rw [hg, hg]
    have he : t + L * (a + u) = t + L * a + L * u := by ring
    rw [he, sub_div]
    ring
  have hd := lastPassage_dilate_of_profiles ⟨L, hL.le⟩ ⟨b - a, sub_nonneg.mpr hab⟩
    hL q hq G F hprofile
  -- Restore the original intervals and cancel the positive vertical scale.
  have hlen : t + L * b - (t + L * a) = L * (b - a) := by ring
  change lastPassage G ⟨(0, b - a), sub_nonneg.mpr hab⟩ =
    lastPassage F ⟨(0, L * (b - a)), mul_nonneg hL.le (sub_nonneg.mpr hab)⟩ / q at hd
  rw [hf, hgshift]
  simp only [hlen]
  rw [hd]
  field_simp

/-- The two physical endpoints agree under the fixed-slab affine change, by
`Real.mul_rpow` (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_endpoints (n L H t x y : ℝ)
    (hn : 0 < n) (hL : 0 < L) :
    t + L * (2 * (x * L ^ (-(2 : ℝ) / 3)) * (n * L) ^ (-(1 : ℝ) / 3)) =
      t + 2 * x * n ^ (-(1 : ℝ) / 3) ∧
    t + L * (1 + 2 * (y * L ^ (-(2 : ℝ) / 3) +
      (H / L - 1) * (n * L) ^ ((1 : ℝ) / 3) / 2) *
        (n * L) ^ (-(1 : ℝ) / 3)) =
      t + H + 2 * y * n ^ (-(1 : ℝ) / 3) := by
  -- The spatial powers multiply to n to the negative one-third.
  have hp : L * L ^ (-(2 : ℝ) / 3) * (n * L) ^ (-(1 : ℝ) / 3) =
      n ^ (-(1 : ℝ) / 3) := by
    rw [Real.mul_rpow hn.le hL.le]
    have hpow : L * L ^ (-(2 : ℝ) / 3) * L ^ (-(1 : ℝ) / 3) = 1 := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      norm_num
    calc
      _ = (L * L ^ (-(2 : ℝ) / 3) * L ^ (-(1 : ℝ) / 3)) *
          n ^ (-(1 : ℝ) / 3) := by ring
      _ = _ := by rw [hpow, one_mul]
  -- The terminal correction converts the unit time gap to H.
  have hd : (n * L) ^ ((1 : ℝ) / 3) * (n * L) ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add (mul_pos hn hL)]
    norm_num
  have he : L * (H / L - 1) = H - L := by field_simp
  constructor
  · calc
      _ = t + 2 * x * (L * L ^ (-(2 : ℝ) / 3) * (n * L) ^ (-(1 : ℝ) / 3)) := by ring
      _ = _ := by rw [hp]
  · calc
      _ = t + L + 2 * y * (L * L ^ (-(2 : ℝ) / 3) * (n * L) ^ (-(1 : ℝ) / 3)) +
          (L * (H / L - 1)) * ((n * L) ^ ((1 : ℝ) / 3) * (n * L) ^ (-(1 : ℝ) / 3)) := by ring
      _ = _ := by rw [hp, hd, he]; ring

/-- The original physical-order guard implies its unit-time counterpart under
the fixed-slab coordinate change (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_unit_order (n x y t s : ℝ) (hn : 1 ≤ n)
    (hd : 1 ≤ ⌊s * n⌋ - ⌊t * n⌋)
    (ho : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n ^ (-(1 : ℝ) / 3)) :
    let d : ℤ := ⌊s * n⌋ - ⌊t * n⌋
    let L : ℝ := (d : ℝ) / n
    let X := x * L ^ (-(2 : ℝ) / 3)
    let Y := y * L ^ (-(2 : ℝ) / 3) + ((s - t) / L - 1) *
      (d : ℝ) ^ ((1 : ℝ) / 3) / 2
    0 + 2 * X * (d : ℝ) ^ (-(1 : ℝ) / 3) ≤
      1 + 2 * Y * (d : ℝ) ^ (-(1 : ℝ) / 3) := by
  intro d L X Y
  -- The positive integer gap gives a strictly increasing affine map.
  have hnpos : 0 < n := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show (0 : ℤ) < d by dsimp [d]; omega)
  have hL : 0 < L := div_pos hdpos hnpos
  have hdL : (d : ℝ) = n * L := by dsimp [L]; field_simp
  -- Its endpoint identities transfer the original order back to unit time.
  obtain ⟨hA, hU⟩ := brownian_fixed_slab_endpoints n L (s - t) t x y hnpos hL
  have hX : t + L * (2 * X * (d : ℝ) ^ (-(1 : ℝ) / 3)) =
      t + 2 * x * n ^ (-(1 : ℝ) / 3) := by simpa only [X, hdL] using hA
  have hY : t + L * (1 + 2 * Y * (d : ℝ) ^ (-(1 : ℝ) / 3)) =
      s + 2 * y * n ^ (-(1 : ℝ) / 3) := by
    simpa only [Y, hdL, add_sub_cancel] using hU
  nlinarith only [hX, hY, ho, hL]

/-- The literal continuum readout scales to unit time with the integer floor
gap, with the physical-order guard transferred to unit time (DOV `E:last-pass`). -/
theorem brownian_fixed_slab_readout_identity {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (n x y t s : ℝ) (hn : 1 ≤ n) (hts : t < s)
    (hd : 1 ≤ ⌊s * n⌋ - ⌊t * n⌋)
    (ho : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n ^ (-(1 : ℝ) / 3))
    (ω : Ω) :
    let d : ℤ := ⌊s * n⌋ - ⌊t * n⌋
    let L : ℝ := (d : ℝ) / n
    let X := x * L ^ (-(2 : ℝ) / 3)
    let Y := y * L ^ (-(2 : ℝ) / 3) + ((s - t) / L - 1) *
      (d : ℝ) ^ ((1 : ℝ) / 3) / 2
    let T : ℤ → Ω → C(ℝ, ℝ) := fun j ω =>
      ⟨fun u => (B (j - ⌊t * n⌋) ω (t + L * u) - B (j - ⌊t * n⌋) ω t) / Real.sqrt L,
        (((B (j - ⌊t * n⌋) ω).continuous.comp
          (continuous_const.add (continuous_const.mul continuous_id))).sub
            continuous_const).div_const _⟩
    brownianPublicContinuumReadout B n x y t s hn hts (by omega) ho ω =
      L ^ ((1 : ℝ) / 3) * brownianPublicContinuumReadout T (d : ℝ) X Y 0 1
        (by exact_mod_cast hd) (by norm_num)
        (by simp only [one_mul, zero_mul, Int.floor_intCast, Int.floor_zero]; omega)
        (brownian_fixed_slab_unit_order n x y t s hn hd ho) ω - n ^ ((2 : ℝ) / 3) * ((s - t) - L)
          := by
  intro d L X Y T
  -- Transfer the physical-order guard and record positivity of both scales.
  have hunit := brownian_fixed_slab_unit_order n x y t s hn hd ho
  change 0 + 2 * X * (d : ℝ) ^ (-(1 : ℝ) / 3) ≤
    1 + 2 * Y * (d : ℝ) ^ (-(1 : ℝ) / 3) at hunit
  have hnpos : 0 < n := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show (0 : ℤ) < d by dsimp [d]; omega)
  have hL : 0 < L := div_pos hdpos hnpos
  have hdL : (d : ℝ) = n * L := by dsimp [L]; field_simp
  -- The affine change matches both physical endpoints exactly.
  obtain ⟨hA, hU⟩ := brownian_fixed_slab_endpoints n L (s - t) t x y hnpos hL
  have hX : t + L * (2 * X * (d : ℝ) ^ (-(1 : ℝ) / 3)) =
      t + 2 * x * n ^ (-(1 : ℝ) / 3) := by simpa only [X, hdL] using hA
  have hY : t + L * (1 + 2 * Y * (d : ℝ) ^ (-(1 : ℝ) / 3)) =
      s + 2 * y * n ^ (-(1 : ℝ) / 3) := by
    simpa only [Y, hdL, add_sub_cancel] using hU
  -- Keep the inclusive d+1 rows; the transformed row -i has original label -floor(tn)-i.
  have hrows : -⌊t * n⌋ - -⌊s * n⌋ = d := by dsimp [d]; ring
  let f : RowProfiles d.toNat := fun i => B (-⌊t * n⌋ - i.val) ω
  let g : RowProfiles d.toNat := fun i => T (-(i.val : ℤ)) ω
  have hlp := brownian_fixed_slab_lastPassage_affine f g t L
    (2 * X * (d : ℝ) ^ (-(1 : ℝ) / 3))
    (1 + 2 * Y * (d : ℝ) ^ (-(1 : ℝ) / 3)) (Real.sqrt L) hL
    (Real.sqrt_pos.2 hL) (by simpa only [zero_add] using hunit)
    (fun i => B (-⌊t * n⌋ - i.val) ω t / Real.sqrt L) (by
      intro i u
      dsimp [f, g, T]
      have hi : -(i.val : ℤ) - ⌊t * n⌋ = -⌊t * n⌋ - i.val := by ring
      rw [hi, sub_div])
  simp only [hX, hY] at hlp
  -- The powers give the fluctuation scale and the literal center correction.
  have hp := brownian_fixed_slab_normalization n L hnpos hL
  have hcancel : (d : ℝ) ^ (-(1 : ℝ) / 6) * (d : ℝ) ^ ((1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hdpos]; norm_num
  have hnorm : L ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((1 : ℝ) / 6) =
      n ^ ((1 : ℝ) / 6) * Real.sqrt L := by
    rw [← hp, ← hdL]
    calc
      _ = (Real.sqrt L * n ^ ((1 : ℝ) / 6)) *
          ((d : ℝ) ^ (-(1 : ℝ) / 6) * (d : ℝ) ^ ((1 : ℝ) / 6)) := by ring
      _ = _ := by rw [hcancel]; ring
  have hsqrt : Real.sqrt d = Real.sqrt n * Real.sqrt L := by
    rw [hdL, Real.sqrt_mul hnpos.le]
  have hncenter : n ^ ((1 : ℝ) / 6) * Real.sqrt n = n ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnpos]
    congr 1; norm_num
  have hsquare : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
  have hspan : L * ((1 + 2 * Y * (d : ℝ) ^ (-(1 : ℝ) / 3)) -
      (2 * X * (d : ℝ) ^ (-(1 : ℝ) / 3))) =
      (s + 2 * y * n ^ (-(1 : ℝ) / 3)) -
        (t + 2 * x * n ^ (-(1 : ℝ) / 3)) := by linarith only [hX, hY]
  -- Reconcile the two Fin carriers before substituting the pathwise comparison.
  unfold brownianPublicContinuumReadout
  dsimp only
  rw [hrows]
  rw [show -⌊(0 : ℝ) * (d : ℝ)⌋ - -⌊1 * (d : ℝ)⌋ = d by simp]
  simp only [zero_mul, Int.floor_zero, neg_zero, sub_zero, zero_add, zero_sub]
  change n ^ ((1 : ℝ) / 6) * (lastPassage f _ - _) =
    L ^ ((1 : ℝ) / 3) * ((d : ℝ) ^ ((1 : ℝ) / 6) *
      (lastPassage g _ - _)) - _
  rw [hlp]
  conv_rhs =>
    lhs
    rw [← mul_assoc, hnorm]
  rw [hsqrt]
  -- The unit center becomes sqrt(n) times L plus the physical spatial span.
  have hc : (n ^ ((1 : ℝ) / 6) * Real.sqrt L) * (Real.sqrt n * Real.sqrt L) *
      (1 + (1 + 2 * Y * (d : ℝ) ^ (-(1 : ℝ) / 3) -
        2 * X * (d : ℝ) ^ (-(1 : ℝ) / 3))) =
      n ^ ((2 : ℝ) / 3) * (L + (s + 2 * y * n ^ (-(1 : ℝ) / 3) -
        (t + 2 * x * n ^ (-(1 : ℝ) / 3)))) := by
    calc
      _ = (n ^ ((1 : ℝ) / 6) * Real.sqrt n) *
          (Real.sqrt L * Real.sqrt L) *
          (1 + (1 + 2 * Y * (d : ℝ) ^ (-(1 : ℝ) / 3) -
            2 * X * (d : ℝ) ^ (-(1 : ℝ) / 3))) := by ring
      _ = _ := by rw [hncenter, hsquare, mul_add, mul_one, mul_assoc, hspan]; ring
  -- Subtracting the original center leaves exactly the signed H-L correction.
  rw [mul_sub, mul_sub]
  linear_combination hc -
    (s - t + (s + 2 * y * n ^ (-(1 : ℝ) / 3) -
      (t + 2 * x * n ^ (-(1 : ℝ) / 3)))) * hncenter

end PathLaws.DL
