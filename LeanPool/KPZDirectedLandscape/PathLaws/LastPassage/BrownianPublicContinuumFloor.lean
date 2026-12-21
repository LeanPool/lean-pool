/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTwoTimeTail

/-! # Brownian public continuum floor -/

@[expose] public section

namespace PathLaws.DL

/-- Flooring a time leaves a nonnegative error smaller than one mesh, as in
DOV `E:last-pass`. The statement includes negative times. -/
theorem brownian_floor_time_error (n t : ℝ) (hn : 0 < n) :
    0 ≤ t - (⌊n * t⌋ : ℝ) / n ∧ t - (⌊n * t⌋ : ℝ) / n < 1 / n := by
  -- The integer floor inequalities hold on the entire real line.
  have hl := Int.floor_le (n * t)
  have hu := Int.lt_floor_add_one (n * t)
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_iff₀ hn).2 (by nlinarith only [hl])
  · apply (lt_div_iff₀ hn).2
    have hd : ((⌊n * t⌋ : ℝ) / n) * n = (⌊n * t⌋ : ℝ) := by field_simp
    nlinarith only [hu, hd]

/-- The spatial correction preserves the physical endpoint in DOV
`E:last-pass`. -/
theorem brownian_floor_physical_endpoint (n x t t₀ : ℝ) (hn : 0 < n) :
    t₀ + 2 * (x + (n ^ ((1 : ℝ) / 3) / 2) * (t - t₀)) *
        n ^ (-(1 : ℝ) / 3) = t + 2 * x * n ^ (-(1 : ℝ) / 3) := by
  -- The two scaling powers cancel.
  have hp : n ^ ((1 : ℝ) / 3) * n ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hn]
    norm_num
  calc
    _ = t₀ + 2 * x * n ^ (-(1 : ℝ) / 3) +
        (t - t₀) * (n ^ ((1 : ℝ) / 3) * n ^ (-(1 : ℝ) / 3)) := by ring
    _ = _ := by rw [hp]; ring

/-- The continuum DOV `E:last-pass` readout on a positive scale, a forward
physical time interval, and an ordered physical spatial interval. -/
noncomputable def brownianPublicContinuumReadout {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (n x y t s : ℝ)
    (_hn : 1 ≤ n) (_hts : t < s)
    (_hrows : -⌊s * n⌋ ≤ -⌊t * n⌋)
    (horder : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤
      s + 2 * y * n ^ (-(1 : ℝ) / 3)) (ω : Ω) : ℝ :=
  let A := t + 2 * x * n ^ (-(1 : ℝ) / 3)
  let Y := s + 2 * y * n ^ (-(1 : ℝ) / 3)
  let ℓ := -⌊t * n⌋
  let k := -⌊s * n⌋
  n ^ ((1 : ℝ) / 6) *
    (lastPassage (fun i : Fin ((ℓ - k).toNat + 1) => B (ℓ - i.val) ω)
      ⟨(A, Y), horder⟩ - Real.sqrt n * ((s - t) + (Y - A)))

/-- The literal DOV `E:last-pass` row is the label of the floored grid time. -/
theorem brownian_floor_grid_label (n t : ℝ) (hn : 0 < n) :
    ((-⌊t * n⌋ : ℤ) : ℝ) = -n * ((⌊n * t⌋ : ℝ) / n) := by
  -- Cancel the positive scale after casting the integer floor.
  rw [Int.cast_neg, mul_comm t n]
  field_simp

/-- Flooring preserves an already-grid time in DOV `E:last-pass`. -/
theorem brownian_floor_grid_time (n : ℝ) (k : ℤ) (hn : 0 < n) :
    (⌊n * ((k : ℝ) / n)⌋ : ℝ) / n = (k : ℝ) / n := by
  -- The scaled grid time is exactly the integer label.
  have h : n * ((k : ℝ) / n) = (k : ℝ) := by field_simp
  rw [h, Int.floor_intCast]

/-- A positive floored gap forces the corresponding physical times to be
strictly ordered, including when either time is negative, as in DOV
`E:last-pass`. -/
theorem brownian_floor_gap_implies_time_order (b n t s : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n)
    (hgap : 1 / b ≤ (⌊n * s⌋ : ℝ) / n - (⌊n * t⌋ : ℝ) / n) : t < s := by
  -- A reversed time order would reverse the integer floors.
  have hn0 : 0 < n := by linarith
  by_contra hnot
  have hst : s ≤ t := le_of_not_gt hnot
  have hscaled : n * s ≤ n * t := mul_le_mul_of_nonneg_left hst hn0.le
  have hfloor : ⌊n * s⌋ ≤ ⌊n * t⌋ := Int.floor_mono hscaled
  have hcast : (⌊n * s⌋ : ℝ) ≤ (⌊n * t⌋ : ℝ) := Int.cast_le.mpr hfloor
  have hquot : (⌊n * s⌋ : ℝ) / n ≤ (⌊n * t⌋ : ℝ) / n :=
    div_le_div_of_nonneg_right hcast hn0.le
  have hgap_pos : 0 < 1 / b := by positivity
  linarith

/-- The signed correction to the center in DOV `E:last-pass`. -/
theorem brownian_floor_center_difference (n t s t₀ s₀ A Y L : ℝ) (hn : 0 < n) :
    n ^ ((1 : ℝ) / 6) * (L - Real.sqrt n * ((s - t) + (Y - A))) =
      n ^ ((1 : ℝ) / 6) * (L - Real.sqrt n * ((s₀ - t₀) + (Y - A))) +
        n ^ ((2 : ℝ) / 3) * ((s₀ - t₀) - (s - t)) := by
  -- Combine the normalization and center powers.
  have hp : n ^ ((1 : ℝ) / 6) * Real.sqrt n = n ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
    congr 1; norm_num
  calc
    _ = n ^ ((1 : ℝ) / 6) * (L - Real.sqrt n * ((s₀ - t₀) + (Y - A))) +
        (n ^ ((1 : ℝ) / 6) * Real.sqrt n) * ((s₀ - t₀) - (s - t)) := by ring
    _ = _ := by rw [hp]

/-- The continuum and floored grid readouts differ by the signed center
correction in DOV `E:last-pass`. The scale and forward-time guards for the
continuum readout follow from `hn` and the strictly positive floored gap; both
row and physical-order guards remain explicit. -/
theorem brownian_continuum_floor_identity {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (b n x y t s : ℝ) (hb : 0 < b) (hn : 1 ≤ n)
    (hrows : -⌊s * n⌋ ≤ -⌊t * n⌋)
    (horder : t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤
      s + 2 * y * n ^ (-(1 : ℝ) / 3))
    (hgap : 1 / b ≤ (⌊n * s⌋ : ℝ) / n - (⌊n * t⌋ : ℝ) / n)
    (hupper : (⌊n * s⌋ : ℝ) / n - (⌊n * t⌋ : ℝ) / n ≤ 2 * b)
    (hx : |x + n ^ ((1 : ℝ) / 3) / 2 * (t - (⌊n * t⌋ : ℝ) / n)| ≤ b)
    (hy : |y + n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n * s⌋ : ℝ) / n)| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (ω : Ω) :
    brownianPublicContinuumReadout B n x y t s hn
      (brownian_floor_gap_implies_time_order b n t s hb hn hgap) hrows horder ω =
      brownianPublicGridReadout B b n
        (x + n ^ ((1 : ℝ) / 3) / 2 * (t - (⌊n * t⌋ : ℝ) / n))
        (y + n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n * s⌋ : ℝ) / n))
        ((⌊n * t⌋ : ℝ) / n) ((⌊n * s⌋ : ℝ) / n) (-⌊t * n⌋) (-⌊s * n⌋)
        hb hn hgap hupper hx hy hscale
        (brownian_floor_grid_label n t (by linarith))
        (brownian_floor_grid_label n s (by linarith)) ω +
      n ^ ((2 : ℝ) / 3) *
        (((⌊n * s⌋ : ℝ) / n - (⌊n * t⌋ : ℝ) / n) - (s - t)) := by
  -- The spatial adjustment makes the two physical intervals equal.
  have ht := brownian_floor_physical_endpoint n x t ((⌊n * t⌋ : ℝ) / n) (by linarith : 0 < n)
  have hs := brownian_floor_physical_endpoint n y s ((⌊n * s⌋ : ℝ) / n) (by linarith : 0 < n)
  simp only [brownianPublicContinuumReadout, brownianPublicGridReadout]
  simp only [ht, hs]
  -- The common last-passage value cancels, leaving the center difference.
  exact brownian_floor_center_difference n t s ((⌊n * t⌋ : ℝ) / n)
    ((⌊n * s⌋ : ℝ) / n) _ _ _ (by linarith)

/-- The spatial move in DOV `E:last-pass` is at most half of the
negative two-thirds scale. -/
theorem brownian_floor_spatial_shift_bound (n t : ℝ) (hn : 0 < n) :
    |n ^ ((1 : ℝ) / 3) / 2 * (t - (⌊n * t⌋ : ℝ) / n)| ≤
      n ^ (-(2 : ℝ) / 3) / 2 := by
  -- Multiply the floor error by the positive spatial scale.
  obtain ⟨hl, hu⟩ := brownian_floor_time_error n t hn
  have hp : 0 ≤ n ^ ((1 : ℝ) / 3) / 2 := by positivity
  have he : n ^ ((1 : ℝ) / 3) / n = n ^ (-(2 : ℝ) / 3) := by
    nth_rw 2 [← Real.rpow_one n]
    rw [← Real.rpow_sub hn]
    congr 1; ring
  rw [abs_of_nonneg (mul_nonneg hp hl)]
  calc
    _ ≤ (n ^ ((1 : ℝ) / 3) / 2) * (1 / n) := mul_le_mul_of_nonneg_left hu.le hp
    _ = _ := by rw [← he]; ring

/-- The signed center correction in DOV `E:last-pass` has magnitude at most
n to the negative one-third. -/
theorem brownian_floor_center_bound (n t s : ℝ) (hn : 0 < n) :
    |n ^ ((2 : ℝ) / 3) *
      (((⌊n * s⌋ : ℝ) / n - (⌊n * t⌋ : ℝ) / n) - (s - t))| ≤
      n ^ (-(1 : ℝ) / 3) := by
  -- Each discarded time lies in the same mesh interval.
  obtain ⟨ht0, ht1⟩ := brownian_floor_time_error n t hn
  obtain ⟨hs0, hs1⟩ := brownian_floor_time_error n s hn
  have hd : |((⌊n * s⌋ : ℝ) / n - (⌊n * t⌋ : ℝ) / n) - (s - t)| ≤ 1 / n := by
    apply abs_le.mpr
    constructor <;> linarith
  have hp : 0 ≤ n ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hn.le _
  have he : n ^ ((2 : ℝ) / 3) / n = n ^ (-(1 : ℝ) / 3) := by
    nth_rw 2 [← Real.rpow_one n]
    rw [← Real.rpow_sub hn]
    congr 1; ring
  rw [abs_mul, abs_of_nonneg hp]
  calc
    _ ≤ n ^ ((2 : ℝ) / 3) * (1 / n) := mul_le_mul_of_nonneg_left hd hp
    _ = _ := by rw [← he]; ring

/-- The compact strict-gap conditions remain valid after flooring and moving
spatial coordinates, on the enlarged DOV `E:last-pass` box. -/
theorem brownian_floor_compact_guards (b n x y t s : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (hnlarge : 2 * b ≤ n)
    (ht : |t| ≤ b) (hs : |s| ≤ b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hgap : 1 / b ≤ s - t) :
    let B := 2 * b + 2
    let t₀ := (⌊n * t⌋ : ℝ) / n
    let s₀ := (⌊n * s⌋ : ℝ) / n
    let x₀ := x + n ^ ((1 : ℝ) / 3) / 2 * (t - t₀)
    let y₀ := y + n ^ ((1 : ℝ) / 3) / 2 * (s - s₀)
    |t₀| ≤ B ∧ |s₀| ≤ B ∧ |x₀| ≤ B ∧ |y₀| ≤ B ∧
      1 / B ≤ s₀ - t₀ ∧ s₀ - t₀ ≤ 2 * B ∧
      -⌊s * n⌋ ≤ -⌊t * n⌋ := by
  dsimp only
  have hn0 : 0 < n := by linarith
  have htwo : 0 < 2 * b := by positivity
  have ht0 := brownian_floor_time_error n t hn0
  have hs0 := brownian_floor_time_error n s hn0
  have hmesh : 1 / n ≤ 1 := by
    exact (div_le_one hn0).2 hn
  have hmeshb : 1 / n ≤ 1 / (2 * b) := by
    exact one_div_le_one_div_of_le htwo hnlarge
  have hrecip : 1 / (2 * b + 2) ≤ 1 / (2 * b) := by
    exact one_div_le_one_div_of_le htwo (by linarith)
  have hhalf : 1 / (2 * b) = (1 / b) / 2 := by field_simp
  have hpow : n ^ (-(2 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hxt := brownian_floor_spatial_shift_bound n t hn0
  have hys := brownian_floor_spatial_shift_bound n s hn0
  have htr := abs_le.mp ht
  have hsr := abs_le.mp hs
  have hxr := abs_le.mp hx
  have hyr := abs_le.mp hy
  have hxt' := abs_le.mp hxt
  have hys' := abs_le.mp hys
  have hrow : -⌊s * n⌋ ≤ -⌊t * n⌋ := by
    have hts : t ≤ s := by
      have hpos : 0 < 1 / b := by positivity
      linarith
    have hf : ⌊t * n⌋ ≤ ⌊s * n⌋ := Int.floor_mono (mul_le_mul_of_nonneg_right hts hn0.le)
    omega
  -- Apply the mesh and shift bounds to each side of the enlarged box.
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩,
    abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, ?_, ?_, hrow⟩ <;> linarith

/-- The enlarged grid scale guard orders the original physical endpoints in
DOV `E:last-pass`, by `grid_physical_endpoints_ordered`. -/
theorem brownian_floor_physical_ordered (b n x y t s : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (hnlarge : 2 * b ≤ n)
    (ht : |t| ≤ b) (hs : |s| ≤ b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hgap : 1 / b ≤ s - t)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * (2 * b + 2) + 1) ≤
      1 / (2 * (2 * b + 2))) :
    t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤
      s + 2 * y * n ^ (-(1 : ℝ) / 3) := by
  -- The compact bounds provide all the grid theorem's guards.
  obtain ⟨_, _, hx₀, hy₀, hg, hu, _⟩ :=
    brownian_floor_compact_guards b n x y t s hb hn hnlarge ht hs hx hy hgap
  have ho := grid_physical_endpoints_ordered (2 * b + 2) n
    (x + n ^ ((1 : ℝ) / 3) / 2 * (t - (⌊n * t⌋ : ℝ) / n))
    (y + n ^ ((1 : ℝ) / 3) / 2 * (s - (⌊n * s⌋ : ℝ) / n))
    ((⌊n * t⌋ : ℝ) / n) ((⌊n * s⌋ : ℝ) / n)
    (by linarith) hn hg hu hx₀ hy₀ hscale
  -- Move the grid endpoints back to the original physical endpoints.
  simpa only [brownian_floor_physical_endpoint n x t _ (by linarith : 0 < n),
    brownian_floor_physical_endpoint n y s _ (by linarith : 0 < n)] using ho

/-- At integer grid times the coordinate and centering corrections of DOV
`E:last-pass` vanish, including for negative labels. -/
theorem brownian_floor_grid_corrections (n : ℝ) (i j : ℤ) (hn : 0 < n) :
    (i : ℝ) / n - (⌊n * ((i : ℝ) / n)⌋ : ℝ) / n = 0 ∧
    (j : ℝ) / n - (⌊n * ((j : ℝ) / n)⌋ : ℝ) / n = 0 ∧
    ((⌊n * ((j : ℝ) / n)⌋ : ℝ) / n -
      (⌊n * ((i : ℝ) / n)⌋ : ℝ) / n) - ((j : ℝ) / n - (i : ℝ) / n) = 0 := by
  -- An integer grid label is unchanged by flooring.
  rw [brownian_floor_grid_time n i hn, brownian_floor_grid_time n j hn]
  simp only [sub_self, and_self]

end PathLaws.DL
