/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorFill.Interior
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Algebra.Order.Floor.Ring

/-! Rounding a subdivided chord in the chart preserves the interior margins and
adds a bounded error to the length of each subsegment. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- Affine interpolation between two integer chart coordinates. -/
noncomputable def corFillInterpolate (a b : ℤ) (t : ℝ) : ℝ :=
  (a : ℝ) + t * ((b : ℝ) - a)

/-- The rounded lattice vertex at the `i`th point of the chord in sheared coordinates. -/
noncomputable def corFillChordVertex (k : ℤ) (x y : Vertex 1) (n i : ℕ) : Vertex 1 :=
  corVtx k ⌊corFillInterpolate (corColumn k x) (corColumn k y) ((i : ℝ) / n)⌋
    ⌊corFillInterpolate (x.2 0) (y.2 0) ((i : ℝ) / n)⌋

theorem corFillChordVertex_zero (k : ℤ) (x y : Vertex 1) (n : ℕ) :
    corFillChordVertex k x y n 0 = x := by
  simp [corFillChordVertex, corFillInterpolate]

theorem corFillChordVertex_end (k : ℤ) (x y : Vertex 1) {n : ℕ} (hn : 0 < n) :
    corFillChordVertex k x y n n = y := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [corFillChordVertex, corFillInterpolate, hn']

private theorem corFill_floor_interpolate_bounds {l u a b : ℤ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
    ⌊corFillInterpolate a b t⌋ ∈ Icc l u := by
  obtain ⟨hl, hu⟩ := ha
  obtain ⟨hl', hu'⟩ := hb
  obtain ⟨ht₀, ht₁⟩ := ht
  have hla : (l : ℝ) ≤ a := by exact_mod_cast hl
  have hlb : (l : ℝ) ≤ b := by exact_mod_cast hl'
  have hua : (a : ℝ) ≤ u := by exact_mod_cast hu
  have hub : (b : ℝ) ≤ u := by exact_mod_cast hu'
  have hcombo : corFillInterpolate a b t = (1 - t) * a + t * b := by
    unfold corFillInterpolate
    ring
  have hlow : (l : ℝ) ≤ corFillInterpolate a b t := by
    rw [hcombo]
    nlinarith only [mul_le_mul_of_nonneg_left hla (sub_nonneg.mpr ht₁),
      mul_le_mul_of_nonneg_left hlb ht₀]
  have hhigh : corFillInterpolate a b t ≤ (u : ℝ) := by
    rw [hcombo]
    nlinarith only [mul_le_mul_of_nonneg_left hua (sub_nonneg.mpr ht₁),
      mul_le_mul_of_nonneg_left hub ht₀]
  exact ⟨Int.le_floor.mpr hlow, by exact_mod_cast (Int.floor_le _).trans hhigh⟩

theorem corFillChordVertex_interior {k N : ℤ} {p x y : Vertex 1} {r m n i : ℕ}
    (hn : 0 < n) (hi : i ≤ n)
    (hx : corFillInterior k N p r m x) (hy : corFillInterior k N p r m y) :
    corFillInterior k N p r m (corFillChordVertex k x y n i) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : (i : ℝ) / n ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast
    hi)⟩
  obtain ⟨hx₁, hx₂, hx₃, hx₄⟩ := hx
  obtain ⟨hy₁, hy₂, hy₃, hy₄⟩ := hy
  unfold corFillInterior corFillChordVertex
  rw [corColumn_corVtx, corVtx_height]
  exact ⟨(corFill_floor_interpolate_bounds ht ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩).1,
    (corFill_floor_interpolate_bounds ht ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩).2,
    (corFill_floor_interpolate_bounds ht ⟨hx₃, hx₄⟩ ⟨hy₃, hy₄⟩).1,
    (corFill_floor_interpolate_bounds ht ⟨hx₃, hx₄⟩ ⟨hy₃, hy₄⟩).2⟩

private theorem corFill_floor_step (a b : ℤ) (n i : ℕ) :
    |(⌊corFillInterpolate a b ((↑(i + 1) : ℝ) / n)⌋ : ℝ) -
      (⌊corFillInterpolate a b ((i : ℝ) / n)⌋ : ℝ) -
      (n : ℝ)⁻¹ * ((b : ℝ) - a)| ≤ 1 := by
  let A := corFillInterpolate a b ((i : ℝ) / n)
  let B := corFillInterpolate a b ((↑(i + 1) : ℝ) / n)
  have heq : B - A = (n : ℝ)⁻¹ * ((b : ℝ) - a) := by
    dsimp only [A, B, corFillInterpolate]
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  change |(⌊B⌋ : ℝ) - (⌊A⌋ : ℝ) - _| ≤ 1
  rw [← heq]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one B, Int.floor_le A],
    by linarith [Int.lt_floor_add_one A, Int.floor_le B]⟩

private theorem corFill_pt2_ext {u v : Pt 1} (h₁ : u.fst = v.fst)
    (h₂ : u.snd 0 = v.snd 0) : u = v := by
  apply WithLp.ofLp_injective
  exact Prod.ext h₁ (PiLp.ext fun i => by rwa [Subsingleton.elim i 0])

private theorem corFill_pt2_basis (a b : ℝ) : pt2 a b = a • pt2 1 0 + b • pt2 0 1 := by
  apply corFill_pt2_ext
  · change a = a * 1 + b * 0
    ring
  · change b = a * 0 + b * 1
    ring

private theorem corFill_seminorm_rounding (σ : Seminorm ℝ (Pt 1)) {a b : ℝ}
    (ha : |a| ≤ 2) (hb : |b| ≤ 1) :
    σ (pt2 a b) ≤ 2 * σ (pt2 1 0) + σ (pt2 0 1) := by
  rw [corFill_pt2_basis]
  refine (map_add_le_add σ _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (apply_nonneg σ _))
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (apply_nonneg σ _))

theorem corFillChordVertex_seminorm_step (σ : Seminorm ℝ (Pt 1)) {k : ℤ}
    (hk : |k| ≤ 1) (x y : Vertex 1) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    σ (point (corFillChordVertex k x y n (i + 1) - corFillChordVertex k x y n i)) ≤
      σ (point (y - x)) / n + (2 * σ (pt2 1 0) + σ (pt2 0 1)) := by
  let U := corFillChordVertex k x y n i
  let V := corFillChordVertex k x y n (i + 1)
  let a := ((corColumn k V : ℤ) : ℝ) - corColumn k U -
    (n : ℝ)⁻¹ * ((corColumn k y : ℝ) - corColumn k x)
  let b := (V.2 0 : ℝ) - U.2 0 - (n : ℝ)⁻¹ * ((y.2 0 : ℝ) - x.2 0)
  have ha : |a| ≤ 1 := by
    simpa only [a, U, V, corFillChordVertex, corColumn_corVtx] using
      corFill_floor_step (corColumn k x) (corColumn k y) n i
  have hb : |b| ≤ 1 := by
    simpa only [b, U, V, corFillChordVertex, corVtx_height] using
      corFill_floor_step (x.2 0) (y.2 0) n i
  have hk' : |(k : ℝ)| ≤ 1 := by exact_mod_cast hk
  have herr : |a - (k : ℝ) * b| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith only [ha, hb, mul_le_mul hk' hb (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 1)]
  have heq : point (V - U) = (n : ℝ)⁻¹ • point (y - x) + pt2 (a - (k : ℝ) * b) b := by
    apply corFill_pt2_ext
    · change (((V.1 - U.1 : ℤ) : ℝ)) = (n : ℝ)⁻¹ * (↑(y.1 - x.1 : ℤ)) + (a - (k : ℝ) * b)
      dsimp only [a, b, corColumn]
      push_cast
      ring
    · change ((V.2 0 - U.2 0 : ℤ) : ℝ) =
        (n : ℝ)⁻¹ * (↑(y.2 0 - x.2 0 : ℤ)) + b
      dsimp only [b]
      push_cast
      ring
  change σ (point (V - U)) ≤ _
  rw [heq]
  refine (map_add_le_add σ _ _).trans (add_le_add ?_ (corFill_seminorm_rounding σ herr hb))
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]

theorem corFillChordVertex_norm_step {k : ℤ} (hk : |k| ≤ 1)
    (x y : Vertex 1) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ‖point (corFillChordVertex k x y n (i + 1)) - point (corFillChordVertex k x y n i)‖ ≤
      ‖point y - point x‖ / n + 3 := by
  have h := corFillChordVertex_seminorm_step (normSeminorm ℝ (Pt 1)) hk x y hn i
  change ‖point _‖ ≤ ‖point (y - x)‖ / n + (2 * ‖pt2 1 0‖ + ‖pt2 0 1‖) at h
  norm_num [apGeom_pt2_norm, point_sub] at h
  exact h

end FPPLattice
