/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicContinuumFloor
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTimeTailEstimates

/-! # Brownian continuum seam localization -/

@[expose] public section

namespace PathLaws.DL

/-- The two floored time gaps and corrected endpoint coordinates satisfy the
compact guards of `brownian_floor_compact_guards` simultaneously. -/
theorem brownian_continuum_seam_floor_guards (b n x y t u s : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (hnlarge : 2 * b ≤ n)
    (ht : |t| ≤ b) (hu : |u| ≤ b) (hs : |s| ≤ b)
    (hx : |x| ≤ b) (hy : |y| ≤ b)
    (htu : 1 / b ≤ u - t) (hus : 1 / b ≤ s - u) :
    let B := 2 * b + 2
    let t₀ := (⌊n * t⌋ : ℝ) / n
    let u₀ := (⌊n * u⌋ : ℝ) / n
    let s₀ := (⌊n * s⌋ : ℝ) / n
    let x₀ := x + n ^ ((1 : ℝ) / 3) / 2 * (t - t₀)
    let y₀ := y + n ^ ((1 : ℝ) / 3) / 2 * (s - s₀)
    1 / B ≤ u₀ - t₀ ∧ 1 / B ≤ s₀ - u₀ ∧ s₀ - t₀ ≤ 2 * B ∧
      |x₀| ≤ B ∧ |y₀| ≤ B ∧
      -⌊u * n⌋ < -⌊t * n⌋ ∧ -⌊s * n⌋ < -⌊u * n⌋ := by
  dsimp only
  -- Apply the accepted compact floor estimates to each subinterval and the full interval.
  obtain ⟨_, _, hxt, _, htu₀, _, _⟩ :=
    brownian_floor_compact_guards b n x x t u hb hn hnlarge ht hu hx hx htu
  obtain ⟨_, _, _, hys, hus₀, _, _⟩ :=
    brownian_floor_compact_guards b n y y u s hb hn hnlarge hu hs hy hy hus
  have hts : 1 / b ≤ s - t := by
    have hp : 0 < 1 / b := by positivity
    linarith
  obtain ⟨_, _, _, _, _, htotal, _⟩ :=
    brownian_floor_compact_guards b n x y t s hb hn hnlarge ht hs hx hy hts
  have hn0 : 0 < n := by linarith
  have hB : 0 < 2 * b + 2 := by linarith
  have hgap : 0 < 1 / (2 * b + 2) := by positivity
  -- Positive grid gaps force strict integer row-label inequalities.
  have hrow₁ : -⌊u * n⌋ < -⌊t * n⌋ := by
    have hc : (⌊n * t⌋ : ℝ) < (⌊n * u⌋ : ℝ) := by
      have h := (div_lt_div_iff₀ hn0 hn0).mp (show (⌊n * t⌋ : ℝ) / n <
        (⌊n * u⌋ : ℝ) / n by linarith)
      nlinarith only [h, hn0]
    have hi : ⌊n * t⌋ < ⌊n * u⌋ := Int.cast_lt.mp hc
    simpa only [mul_comm u n, mul_comm t n, neg_lt_neg_iff] using hi
  have hrow₂ : -⌊s * n⌋ < -⌊u * n⌋ := by
    have hc : (⌊n * u⌋ : ℝ) < (⌊n * s⌋ : ℝ) := by
      have h := (div_lt_div_iff₀ hn0 hn0).mp (show (⌊n * u⌋ : ℝ) / n <
        (⌊n * s⌋ : ℝ) / n by linarith)
      nlinarith only [h, hn0]
    have hi : ⌊n * u⌋ < ⌊n * s⌋ := Int.cast_lt.mp hc
    simpa only [mul_comm s n, mul_comm u n, neg_lt_neg_iff] using hi
  exact ⟨htu₀, hus₀, htotal, hxt, hys, hrow₁, hrow₂⟩

/-- The spatial coordinates in `brownian_greatest_cut_spatial_localization`
transfer to literal physical coordinates, using `brownian_floor_physical_endpoint`
and `brownian_floor_spatial_shift_bound`. -/
theorem brownian_continuum_seam_coordinate_bound (n x y t u s v R m b : ℝ)
    (hn : 1 ≤ n) (hy : |y| ≤ b)
    (hbound :
      |(x + n ^ ((1 : ℝ) / 3) / 2 * (t - (⌊n * t⌋ : ℝ) / n)) +
          n ^ ((1 : ℝ) / 3) *
            (v - (t + 2 * x * n ^ (-(1 : ℝ) / 3)) -
              ((⌊n * u⌋ : ℝ) / n - (⌊n * t⌋ : ℝ) / n)) / 2 -
          (y + n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n * s⌋ : ℝ) / n))| ≤
        m * R ^ ((1 : ℝ) / 3)) :
    |(v - u) / (2 * n ^ (-(1 : ℝ) / 3))| ≤
      b + m * R ^ ((1 : ℝ) / 3) + 1 := by
  have hn0 : 0 < n := by linarith
  have hp : n ^ ((1 : ℝ) / 3) * n ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hn0]
    norm_num
  have hu := brownian_floor_spatial_shift_bound n u hn0
  have hs := brownian_floor_spatial_shift_bound n s hn0
  have hpow : n ^ (-(2 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  -- The floored coordinate differs from the literal coordinate by the two floor shifts.
  have heq :
      (v - u) / (2 * n ^ (-(1 : ℝ) / 3)) =
        ((x + n ^ ((1 : ℝ) / 3) / 2 * (t - (⌊n * t⌋ : ℝ) / n)) +
          n ^ ((1 : ℝ) / 3) *
            (v - (t + 2 * x * n ^ (-(1 : ℝ) / 3)) -
              ((⌊n * u⌋ : ℝ) / n - (⌊n * t⌋ : ℝ) / n)) / 2 -
          (y + n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n * s⌋ : ℝ) / n))) +
          y + n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n * s⌋ : ℝ) / n) -
          n ^ ((1 : ℝ) / 3) / 2 * (u - (⌊n * u⌋ : ℝ) / n) := by
    have hrecip : (2 * n ^ (-(1 : ℝ) / 3))⁻¹ = n ^ ((1 : ℝ) / 3) / 2 := by
      apply inv_eq_of_mul_eq_one_left
      nlinarith only [hp]
    rw [div_eq_mul_inv, hrecip]
    linear_combination x * hp
  -- Apply the triangle inequality and the two uniform shift estimates.
  rw [heq]
  calc
    |_| ≤ |(x + n ^ ((1 : ℝ) / 3) / 2 * (t - (⌊n * t⌋ : ℝ) / n)) +
          n ^ ((1 : ℝ) / 3) *
            (v - (t + 2 * x * n ^ (-(1 : ℝ) / 3)) -
              ((⌊n * u⌋ : ℝ) / n - (⌊n * t⌋ : ℝ) / n)) / 2 -
          (y + n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n * s⌋ : ℝ) / n))| +
          |y| + |n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n * s⌋ : ℝ) / n)| +
          |n ^ ((1 : ℝ) / 3) / 2 * (u - (⌊n * u⌋ : ℝ) / n)| := by
            have h₁ := abs_add_le ((x + n ^ ((1 : ℝ) / 3) / 2 * (t - (⌊n * t⌋ : ℝ) / n)) +
              n ^ ((1 : ℝ) / 3) * (v - (t + 2 * x * n ^ (-(1 : ℝ) / 3)) -
                ((⌊n * u⌋ : ℝ) / n - (⌊n * t⌋ : ℝ) / n)) / 2 -
              (y + n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n * s⌋ : ℝ) / n))) y
            have h₂ := abs_add_le (((x + n ^ ((1 : ℝ) / 3) / 2 * (t - (⌊n * t⌋ : ℝ) / n)) +
              n ^ ((1 : ℝ) / 3) * (v - (t + 2 * x * n ^ (-(1 : ℝ) / 3)) -
                ((⌊n * u⌋ : ℝ) / n - (⌊n * t⌋ : ℝ) / n)) / 2 -
              (y + n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n * s⌋ : ℝ) / n))) + y)
              (n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n * s⌋ : ℝ) / n))
            refine (abs_sub _ _).trans ?_
            linarith
    _ ≤ b + m * R ^ ((1 : ℝ) / 3) + 1 := by linarith

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The accepted `brownian_greatest_cut_spatial_localization` bound on the
literal floor labels and physical endpoints of DOV `E:last-pass`. -/
theorem brownian_continuum_seam_localization_guarded (b : ℝ) (hb : 0 < b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n x y t u s : ℝ), 1 ≤ n → 2 * b ≤ n → 2 * b + 2 ≤ n →
      |t| ≤ b → |u| ≤ b → |s| ≤ b → |x| ≤ b → |y| ≤ b →
      1 / b ≤ u - t → 1 / b ≤ s - u →
    ∀ (hphysical : t + 2 * x * n ^ (-(1 : ℝ) / 3) <
      s + 2 * y * n ^ (-(1 : ℝ) / 3)),
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
    ∀ m : ℝ, 0 < m →
      let ℓ := -⌊t * n⌋
      let jmid := -⌊u * n⌋
      let jend := -⌊s * n⌋
      let a := (ℓ - jmid).toNat
      let d := (jmid - jend).toNat - 1
      let A := t + 2 * x * n ^ (-(1 : ℝ) / 3)
      let Y := s + 2 * y * n ^ (-(1 : ℝ) / 3)
      ∃ E : Set Ω, NullMeasurableSet E μ ∧
        μ.real E ≤ C * Real.exp (-c * m ^ ((3 : ℝ) / 4)) ∧
        a + d + 1 = (ℓ - jend).toNat ∧
        ∀ ω ∉ E,
          let f : RowProfiles (a + d + 1) := fun i => W (ℓ - i.val) ω
          let xy : TimeInterval := ⟨(A, Y), hphysical.le⟩
          (∃ z : Set.Icc A Y,
            lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
              lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
                lastPassage f xy ∧
            ∀ w : Set.Icc A Y,
              lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
                lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
                  lastPassage f xy → w.val ≤ z.val) ∧
          ∀ z : Set.Icc A Y,
            lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
              lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
                lastPassage f xy →
            (∀ w : Set.Icc A Y,
              lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
                lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
                  lastPassage f xy → w.val ≤ z.val) →
            |(z.val - u) / (2 * n ^ (-(1 : ℝ) / 3))| ≤
              b + 1 + m * (2 * (2 * b + 2)) ^ ((1 : ℝ) / 3) := by
  let B := 2 * b + 2
  have hB : 0 < B := by dsimp [B]; linarith
  obtain ⟨C, c, hC, hc, hloc⟩ := brownian_greatest_cut_spatial_localization B hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro n x y t u s hn hnlarge hnB ht hu hs hx hy htu hus hphysical Ω _ μ _ W hW hind m hm
  let t₀ := (⌊n * t⌋ : ℝ) / n
  let u₀ := (⌊n * u⌋ : ℝ) / n
  let s₀ := (⌊n * s⌋ : ℝ) / n
  let H := u₀ - t₀
  let R := s₀ - u₀
  let x₀ := x + n ^ ((1 : ℝ) / 3) / 2 * (t - t₀)
  let y₀ := y + n ^ ((1 : ℝ) / 3) / 2 * (s - s₀)
  let ℓ := -⌊t * n⌋
  let jmid := -⌊u * n⌋
  let jend := -⌊s * n⌋
  let a := (ℓ - jmid).toNat
  let d := (jmid - jend).toNat - 1
  let A := t + 2 * x * n ^ (-(1 : ℝ) / 3)
  let Y := s + 2 * y * n ^ (-(1 : ℝ) / 3)
  change ∃ E : Set Ω, _
  -- The compact estimates provide positive floor gaps and strict row differences.
  obtain ⟨hH, hR, htotal, hx₀, hy₀, hrow₁, hrow₂⟩ :=
    brownian_continuum_seam_floor_guards b n x y t u s hb hn hnlarge ht hu hs hx hy htu hus
  have hn0 : 0 < n := by linarith
  have hRpos : 0 < R := lt_of_lt_of_le (one_div_pos.mpr hB) hR
  have hr : 1 / n ≤ R := (one_div_le_one_div_of_le hB hnB).trans hR
  have hsum : H + R ≤ 2 * B := by dsimp [H, R]; linarith
  -- The endpoint corrections leave the literal physical interval unchanged.
  have hA : t₀ + 2 * x₀ * n ^ (-(1 : ℝ) / 3) = A :=
    brownian_floor_physical_endpoint n x t t₀ hn0
  have hY : s₀ + 2 * y₀ * n ^ (-(1 : ℝ) / 3) = Y :=
    brownian_floor_physical_endpoint n y s s₀ hn0
  have hduration : H + R + 2 * (y₀ - x₀) * n ^ (-(1 : ℝ) / 3) = Y - A := by
    dsimp [H, R]; nlinarith only [hA, hY]
  have hD : 0 < H + R + 2 * (y₀ - x₀) * n ^ (-(1 : ℝ) / 3) := by
    rw [hduration]; exact sub_pos.mpr hphysical
  -- Convert strict row differences to the two natural counts and the full count.
  have hrow₁' : jmid < ℓ := hrow₁
  have hrow₂' : jend < jmid := hrow₂
  have haint : (a : ℤ) = ℓ - jmid := Int.toNat_of_nonneg (by omega)
  have hdint : ((d + 1 : ℕ) : ℤ) = jmid - jend := by
    have h := Int.toNat_of_nonneg (show 0 ≤ jmid - jend by omega)
    have hp : 1 ≤ (jmid - jend).toNat := by omega
    dsimp [d]; omega
  have hcount : a + d + 1 = (ℓ - jend).toNat := by
    have h := Int.toNat_of_nonneg (show 0 ≤ ℓ - jend by omega)
    omega
  have hlabelt := brownian_floor_grid_label n t hn0
  have hlabelu := brownian_floor_grid_label n u hn0
  have hlabels := brownian_floor_grid_label n s hn0
  have ha : (a : ℝ) = n * H := by
    have hh : (a : ℝ) = (ℓ : ℝ) - (jmid : ℝ) := by exact_mod_cast haint
    dsimp [H, t₀, u₀, ℓ, jmid] at hh ⊢
    rw [hlabelt, hlabelu] at hh
    nlinarith only [hh]
  have hd : ((d + 1 : ℕ) : ℝ) = n * R := by
    have hh : ((d + 1 : ℕ) : ℝ) = (jmid : ℝ) - (jend : ℝ) := by exact_mod_cast hdint
    dsimp [R, u₀, s₀, jmid, jend] at hh ⊢
    rw [hlabelu, hlabels] at hh
    nlinarith only [hh]
  have hℓ : ℓ = jend + (a + d + 1 : ℕ) := by omega
  -- Reference laws are obtained for the two actual row counts.
  obtain ⟨Pp, hPp, hPpB, hPpi⟩ := brownian_public_reference_model_law μ W hW hind (a + 1)
  obtain ⟨Pq, hPq, hPqB, hPqi⟩ := brownian_public_reference_model_law μ W hW hind (d + 1)
  obtain ⟨E, hE, hmass, hgood⟩ :=
    @hloc n H R x₀ y₀ hn hH hr hsum hx₀ hy₀ hD a d ha hd Ω _ μ inferInstance
      W hW hind ℓ jend hℓ A Pp hPp hPpB hPpi Pq hPq hPqB hPqi m hm
  refine ⟨E, hE, hmass, hcount, ?_⟩
  intro ω hω
  have hAY : A + (⟨H + R + 2 * (y₀ - x₀) * n ^ (-(1 : ℝ) / 3), hD.le⟩ : ℝ≥0) = Y := by
    change A + (H + R + 2 * (y₀ - x₀) * n ^ (-(1 : ℝ) / 3)) = Y
    rw [hduration]; ring
  have hg := hgood ω hω
  -- Transport the dependent interval and its seam subtype along the endpoint equality.
  have htransport : ∀ (Z : ℝ) (hZ : A ≤ Z),
      A + (⟨H + R + 2 * (y₀ - x₀) * n ^ (-(1 : ℝ) / 3), hD.le⟩ : ℝ≥0) = Z →
      let f : RowProfiles (a + d + 1) := fun i => W (ℓ - i.val) ω
      let xy : TimeInterval := ⟨(A, Z), hZ⟩
      (∃ z : Set.Icc A Z,
        lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
          lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
            lastPassage f xy ∧
        ∀ w : Set.Icc A Z,
          lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
            lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
              lastPassage f xy → w.val ≤ z.val) ∧
      ∀ z : Set.Icc A Z,
        lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
          lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
            lastPassage f xy →
        (∀ w : Set.Icc A Z,
          lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
            lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
              lastPassage f xy → w.val ≤ z.val) →
        |(z.val - u) / (2 * n ^ (-(1 : ℝ) / 3))| ≤
          b + 1 + m * (2 * B) ^ ((1 : ℝ) / 3) := by
    intro Z hZ heq
    subst Z
    refine ⟨hg.1, ?_⟩
    intro z hz hgreat
    have hcoord := hg.2 z hz hgreat
    -- Both floor shifts are uniformly small, while R has a fixed upper bound.
    have hphysicalBound := brownian_continuum_seam_coordinate_bound n x y t u s z.val R m b hn hy
      hcoord
    have hRupper : R ≤ 2 * B := by linarith [hH, hsum, one_div_pos.mpr hB]
    have hrpow : R ^ ((1 : ℝ) / 3) ≤ (2 * B) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hRpos.le hRupper (by norm_num)
    have := mul_le_mul_of_nonneg_left hrpow hm.le
    linarith
  exact htransport Y hphysical.le hAY

/-- Fixed strict times and spatial endpoints meet the guards of
`brownian_continuum_seam_localization_guarded` eventually at real scales. -/
theorem brownian_continuum_seam_eventual_guards (x y t u s : ℝ)
    (htu : t < u) (hus : u < s) :
    ∃ b : ℝ, 0 < b ∧ |t| ≤ b ∧ |u| ≤ b ∧ |s| ≤ b ∧ |x| ≤ b ∧ |y| ≤ b ∧
      1 / b ≤ u - t ∧ 1 / b ≤ s - u ∧
      ∀ᶠ n : ℝ in Filter.atTop, 1 ≤ n ∧ 2 * b ≤ n ∧ 2 * b + 2 ≤ n ∧
        t + 2 * x * n ^ (-(1 : ℝ) / 3) < s + 2 * y * n ^ (-(1 : ℝ) / 3) := by
  let g := u - t
  let h := s - u
  have hg : 0 < g := sub_pos.mpr htu
  have hh : 0 < h := sub_pos.mpr hus
  let b := 1 + |t| + |u| + |s| + |x| + |y| + 1 / g + 1 / h
  have hb : 0 < b := by dsimp [b]; positivity
  have ht0 := abs_nonneg t
  have hu0 := abs_nonneg u
  have hs0 := abs_nonneg s
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  have hg0 : 0 ≤ 1 / g := one_div_nonneg.mpr hg.le
  have hh0 : 0 ≤ 1 / h := one_div_nonneg.mpr hh.le
  have hbt : |t| ≤ b := by dsimp [b]; linarith
  have hbu : |u| ≤ b := by dsimp [b]; linarith
  have hbs : |s| ≤ b := by dsimp [b]; linarith
  have hbx : |x| ≤ b := by dsimp [b]; linarith
  have hby : |y| ≤ b := by dsimp [b]; linarith
  have hbg : 1 / b ≤ g := by
    apply (div_le_iff₀ hb).2
    have hbg' : 1 / g ≤ b := by dsimp [b]; linarith
    have heq : 1 / g * g = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hbg' hg.le]
  have hbh : 1 / b ≤ h := by
    apply (div_le_iff₀ hb).2
    have hbh' : 1 / h ≤ b := by dsimp [b]; linarith
    have heq : 1 / h * h = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hbh' hh.le]
  refine ⟨b, hb, hbt, hbu, hbs, hbx, hby, hbg, hbh, ?_⟩
  -- The one-third power vanishes, so the fixed positive time gap dominates the endpoint shift.
  have hpow : Filter.Tendsto (fun n : ℝ => n ^ (-(1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
    simpa only [neg_div] using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num))
  have hshift : Filter.Tendsto (fun n : ℝ => 2 * (y - x) * n ^ (-(1 : ℝ) / 3))
      Filter.atTop (nhds 0) := by simpa only [mul_zero] using hpow.const_mul (2 * (y - x))
  have hgap : 0 < s - t := sub_pos.mpr (lt_trans htu hus)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    Filter.eventually_ge_atTop (2 * b), Filter.eventually_ge_atTop (2 * b + 2),
    hshift.eventually (eventually_gt_nhds (neg_lt_zero.mpr hgap))] with n hn hnlarge hnB hshift'
  refine ⟨hn, hnlarge, hnB, ?_⟩
  nlinarith only [hshift']

/-- Fixed-time continuum seam localization, obtained from
`brownian_continuum_seam_localization_guarded` and
`brownian_continuum_seam_eventual_guards` in DOV `E:last-pass`. -/
theorem brownian_continuum_seam_localization
    (x y t u s : ℝ) (htu : t < u) (hus : u < s)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ) :
    ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
      ∀ᶠ n : ℝ in Filter.atTop,
        ∃ hphysical : t + 2 * x * n ^ (-(1 : ℝ) / 3) <
            s + 2 * y * n ^ (-(1 : ℝ) / 3),
        ∀ m : ℝ, 0 < m →
          let ℓ := -⌊t * n⌋
          let jmid := -⌊u * n⌋
          let jend := -⌊s * n⌋
          let a := (ℓ - jmid).toNat
          let d := (jmid - jend).toNat - 1
          let A := t + 2 * x * n ^ (-(1 : ℝ) / 3)
          let Y := s + 2 * y * n ^ (-(1 : ℝ) / 3)
          ∃ E : Set Ω, NullMeasurableSet E μ ∧
            μ.real E ≤ C * Real.exp (-c * m ^ ((3 : ℝ) / 4)) ∧
            a + d + 1 = (ℓ - jend).toNat ∧
            ∀ ω ∉ E,
              let f : RowProfiles (a + d + 1) := fun i => W (ℓ - i.val) ω
              let xy : TimeInterval := ⟨(A, Y), hphysical.le⟩
              (∃ z : Set.Icc A Y,
                lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
                  lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
                    lastPassage f xy ∧
                ∀ w : Set.Icc A Y,
                  lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
                    lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
                      lastPassage f xy → w.val ≤ z.val) ∧
              ∀ z : Set.Icc A Y,
                lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam z) +
                  lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam z) =
                    lastPassage f xy →
                (∀ w : Set.Icc A Y,
                  lastPassage (prefixRows (a := a) (b := d + 1) f) (xy.leftOfSeam w) +
                    lastPassage (commonRowSuffix (a := a) (b := d + 1) f) (xy.rightOfSeam w) =
                      lastPassage f xy → w.val ≤ z.val) →
                |(z.val - u) / (2 * n ^ (-(1 : ℝ) / 3))| ≤
                  b + 1 + m * (2 * (2 * b + 2)) ^ ((1 : ℝ) / 3) := by
  -- Choose the compact radius and the scale-independent localization constants.
  obtain ⟨b, hb, ht, hu, hs, hx, hy, htu', hus', hlarge⟩ :=
    brownian_continuum_seam_eventual_guards x y t u s htu hus
  obtain ⟨C, c, hC, hc, hloc⟩ := brownian_continuum_seam_localization_guarded b hb
  refine ⟨b, C, c, hb, hC, hc, ?_⟩
  -- Apply the guarded theorem at each sufficiently large real scale.
  filter_upwards [hlarge] with n hn
  obtain ⟨hn1, hnlarge, hnB, hphysical⟩ := hn
  refine ⟨hphysical, ?_⟩
  intro m hm
  exact hloc n x y t u s hn1 hnlarge hnB ht hu hs hx hy htu' hus'
    hphysical μ W hW hind m hm

end PathLaws.DL

end
