/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarFacing

/-! Localizing support contacts of a normalized compact planar body by
tilting a linear functional through a short interval of slopes. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets MeasureTheory Set
open scoped BigOperators

private theorem rotated_coordinate_dist (α : ℝ) (p q : Space 2) :
    dist p q ≤ |proj α p - proj α q| + |proj (α + Real.pi / 2) p - proj (α + Real.pi / 2) q| := by
  let X := p 0 - q 0
  let Y := p 1 - q 1
  let a := proj α p - proj α q
  let b := proj (α + Real.pi / 2) p - proj (α + Real.pi / 2) q
  have ha : a = X * Real.cos α + Y * Real.sin α := by simp [a, X, Y, proj]; ring
  have hb : b = -X * Real.sin α + Y * Real.cos α := by
    simp [b, X, Y, proj, Real.cos_add, Real.sin_add]; ring
  have he : dist p q ^ 2 = a ^ 2 + b ^ 2 := by
    rw [ha, hb, dist_sq_eq]
    dsimp [X, Y]
    linear_combination -((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * Real.sin_sq_add_cos_sq α
  change dist p q ≤ |a| + |b|
  nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b, mul_nonneg (abs_nonneg a)
    (abs_nonneg b),
    dist_nonneg (x := p) (y := q)]

/-- In every short fan of supporting directions there is a contact whose
whole shallow cap lies in a small ball. Here the supporting functional is
the primary projection plus a slope times its perpendicular projection.
The explicit bound applies to any prescribed positive integer grid size. -/
theorem exists_localized_support {K : Set (Space 2)} (hK : IsCompact K) (hn : K.Nonempty)
    (hout : K ⊆ Metric.closedBall (0 : Space 2) 2)
    (α : ℝ) {τ β : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hβ : 0 ≤ β)
    (N : ℕ) (hN : 0 < N) :
    let X := proj α
    let Y := proj (α + Real.pi / 2)
    ∃ m ∈ Icc 0 τ, ∃ p ∈ K,
      (∀ q ∈ K, X q + m * Y q ≤ X p + m * Y p) ∧
      ∀ q ∈ K, (X p + m * Y p) - (X q + m * Y q) ≤ β →
        dist p q ≤ β + 2 * (4 / (N : ℝ) + β / ((τ / (N : ℝ)) / 2)) := by
  classical
  let X := proj α
  let Y := proj (α + Real.pi / 2)
  let f (m : ℝ) (p : Space 2) := X p + m * Y p
  have hcontinuous (m : ℝ) : Continuous (f m) :=
    (continuous_proj α).add (continuous_const.mul (continuous_proj _))
  choose P hP hm using fun m : ℝ => hK.exists_isMaxOn hn (hcontinuous m).continuousOn
  have hmax (m : ℝ) (q : Space 2) (hq : q ∈ K) : f m q ≤ f m (P m) := isMaxOn_iff.mp (hm m) q hq
  have hybound (m : ℝ) : |Y (P m)| ≤ 2 := (abs_proj_le_norm _ _).trans (by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hout (hP m))
  have hmono {l r : ℝ} (hlr : l < r) : Y (P l) ≤ Y (P r) := by
    have h1 := hmax l (P r) (hP _)
    have h2 := hmax r (P l) (hP _)
    dsimp only [f] at h1 h2
    by_contra! hrev
    nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr hrev)]
  have hnr : 0 < (N : ℝ) := by exact_mod_cast hN
  let step := τ / (N : ℝ)
  have hs : 0 < step := div_pos hτ hnr
  let grid (i : ℕ) := (i : ℝ) * step
  have hstep (i : ℕ) : grid (i + 1) = grid i + step := by dsimp [grid]; push_cast; ring
  have hend : grid N = τ := by dsimp [grid, step]; field_simp [hnr.ne']
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, (Y (P (grid (i + 1))) - Y (P (grid i)))) =
       Y (P (grid n)) - Y (P (grid 0)) := Finset.sum_range_sub (fun i => Y (P (grid i))) n
  obtain ⟨i, hi, hshort⟩ : ∃ i < N, Y (P (grid (i + 1))) - Y (P (grid i)) ≤ 4 / (N : ℝ) := by
    by_contra! hh
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega : N ≠ 0))
      (fun i (hi : i ∈ Finset.range N) => hh i (Finset.mem_range.mp hi))
    rw [hsum] at hlt
    have hx : (∑ _i ∈ Finset.range N, 4 / (N : ℝ)) = 4 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hnr.ne']
    rw [hx] at hlt
    linarith [(abs_le.mp (hybound (grid N))).2, (abs_le.mp (hybound (grid 0))).1]
  let l := grid i
  let r := grid (i + 1)
  let e := step / 2
  let m := l + e
  have he : 0 < e := half_pos hs
  have hml : l = m - e := by dsimp [m]; ring
  have hmr : r = m + e := by dsimp [r, m, l, e]; rw [hstep]; ring
  have hl0 : 0 ≤ l := mul_nonneg (Nat.cast_nonneg _) hs.le
  have hrτ : r ≤ τ := by
    rw [← hend]
    apply mul_le_mul_of_nonneg_right _ hs.le
    exact_mod_cast Nat.succ_le_of_lt hi
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 1 := by linarith
  have hlm : l < m := by linarith
  have hmr' : m < r := by linarith
  have hly := hmono hlm
  have hry := hmono hmr'
  change Y (P r) - Y (P l) ≤ _ at hshort
  refine ⟨m, ⟨hm0, by linarith⟩, P m, hP m, hmax m,?_⟩
  intro q hq hcap
  have hmid := hmax m q hq
  have h1 := hmax l q hq
  have h2 := hmax r q hq
  have h3 := hmax m (P l) (hP _)
  have h4 := hmax m (P r) (hP _)
  dsimp only [f] at hmid h1 h2 h3 h4
  have hlcap : Y (P l) - Y q ≤ β / e := by
    apply (le_div_iff₀ he).mpr
    have hl' : X q + (m - e) * Y q ≤ X (P l) + (m - e) * Y (P l) := by
      simpa only [← hml] using h1
    nlinarith
  have hrcap : Y q - Y (P r) ≤ β / e := by
    apply (le_div_iff₀ he).mpr
    have hr' : X q + (m + e) * Y q ≤ X (P r) + (m + e) * Y (P r) := by
      simpa only [← hmr] using h2
    nlinarith
  let E := 4 / (N : ℝ) + β / e
  have hY : |Y (P m) - Y q| ≤ E := abs_le.mpr ⟨by dsimp [E]; linarith, by dsimp [E]; linarith⟩
  have hmul : |m * (Y (P m) - Y q)| ≤ E := by
    rw [abs_mul, abs_of_nonneg hm0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm1).trans hY
  have hX : |X (P m) - X q| ≤ β + E := by
    obtain ⟨hᵢ, hⱼ⟩ := abs_le.mp hmul
    apply abs_le.mpr
    constructor <;> nlinarith
  have hd := rotated_coordinate_dist α (P m) q
  change dist (P m) q ≤ |X (P m) - X q| + |Y (P m) - Y q| at hd
  change dist (P m) q ≤ β + 2 * E
  linarith

end OpaqueSets
