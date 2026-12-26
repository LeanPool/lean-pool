/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import Mathlib.Data.PNat.Basic
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! The constant-speed interpolation of a lattice walk and its two chart coordinates. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- Piecewise-linear interpolation along the walk, parametrized over length `n`. -/
noncomputable def corPathInterpolant {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (n : ℕ+) (t : ℝ) : Pt 1 :=
  point u + ∑ i ∈ Finset.range γ.length,
    (max 0 (min 1 (γ.length * t / (n.val : ℝ) - i))) •
      (point (γ.getVert (i + 1)) - point (γ.getVert i))

/-- Largest normalized sheared distance of the path from its chord over the interval. -/
noncomputable def corChordError (k : ℤ) (X : ℝ → Pt 1) (l : ℝ) (s : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ⨆ t : Set.Icc (0 : ℝ) 1,
    ENNReal.ofReal (corPointRadius k (X (l + t.val * s.val) -
      ((1 - t.val) • X l + t.val • X (l + s.val))) / s.val)

/-- The column coordinate, extended linearly to points in the plane. -/
noncomputable def corColumnCoord (k : ℤ) : Pt 1 →ₗ[ℝ] ℝ where
  toFun x := x.fst + (k : ℝ) * x.snd 0
  map_add' x y := by
    change x.fst + y.fst + (k : ℝ) * (x.snd 0 + y.snd 0) = _
    ring
  map_smul' c x := by
    change c * x.fst + (k : ℝ) * (c * x.snd 0) = c * (x.fst + (k : ℝ) * x.snd 0)
    ring

/-- The height coordinate, extended linearly to points in the plane. -/
noncomputable def corHeightCoord : Pt 1 →ₗ[ℝ] ℝ where
  toFun x := x.snd 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem corPointRadius_eq_max (k : ℤ) (x : Pt 1) :
    corPointRadius k x = max |corColumnCoord k x| |corHeightCoord x| := rfl

theorem corColumnCoord_point (k : ℤ) (x : Vertex 1) :
    corColumnCoord k (point x) = (corColumn k x : ℝ) := by
  change (x.1 : ℝ) + (k : ℝ) * (x.2 0 : ℝ) = _
  rw [corColumn, Int.cast_add, Int.cast_mul]

theorem corHeightCoord_point (x : Vertex 1) :
    corHeightCoord (point x) = (x.2 0 : ℝ) := rfl

private noncomputable def clampStep (a : ℝ) (i : ℕ) : ℝ :=
  max 0 (min 1 (a - i))

private theorem clampStep_eq (a : ℝ) (i : ℕ) :
    clampStep a i = max 0 (a - i) - max 0 (a - (i + 1 : ℕ)) := by
  rw [clampStep, Nat.cast_add, Nat.cast_one]
  rcases le_total a i with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left (by linarith : a - ((i : ℝ) + 1) ≤ 0),
      max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h)), sub_zero]
  · rcases le_total a ((i : ℝ) + 1) with hi | hi
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr hi), sub_zero,
        min_eq_right (by linarith : a - i ≤ 1), max_eq_right (sub_nonneg.mpr h)]
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr hi),
        min_eq_left (by linarith : 1 ≤ a - i), max_eq_right zero_le_one]
      ring

private theorem sum_clampStep (a : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, clampStep a i = max 0 a - max 0 (a - m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, clampStep_eq]; ring

private theorem sum_clampStep_sub_le {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    ∑ i ∈ Finset.range m, (clampStep b i - clampStep a i) ≤ b - a := by
  rw [Finset.sum_sub_distrib, sum_clampStep, sum_clampStep]
  have h₁ : max 0 (a - m) ≤ max 0 (b - m) :=
    max_le_max le_rfl (sub_le_sub_right hab _)
  have h₂ : max 0 b - max 0 a ≤ b - a := by
    rw [sub_le_iff_le_add, max_le_iff]
    constructor
    · linarith [le_max_left (0 : ℝ) a]
    · linarith [le_max_right (0 : ℝ) a]
  linarith

theorem corPathInterpolant_radius_le {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (n : ℕ+) {k : ℤ} (hk : |k| ≤ 1) (t t' : ℝ) :
    corPointRadius k (corPathInterpolant γ n t' - corPathInterpolant γ n t) ≤
      ((γ.length : ℝ) / n.val) * |t' - t| := by
  have hn : (0 : ℝ) < n.val := by exact_mod_cast n.pos
  have hcoord (f : Pt 1 →ₗ[ℝ] ℝ)
      (hf : ∀ x, |f x| ≤ corPointRadius k x) (a b : ℝ) (hab : a ≤ b) :
      |f (corPathInterpolant γ n b - corPathInterpolant γ n a)| ≤
        ((γ.length : ℝ) / n.val) * (b - a) := by
    let x : ℝ := γ.length * a / n.val
    let y : ℝ := γ.length * b / n.val
    have hxy : x ≤ y := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)) hn.le
    let D (i : ℕ) := f (point (γ.getVert (i + 1)) - point (γ.getVert i))
    have hrewrite :
        f (corPathInterpolant γ n b - corPathInterpolant γ n a) =
          ∑ i ∈ Finset.range γ.length, (clampStep y i - clampStep x i) * D i := by
      simp only [corPathInterpolant, map_sub, map_sum, map_smul, smul_eq_mul,
        add_sub_add_left_eq_sub, Finset.sum_sub_distrib, sub_mul, x, y, D, clampStep]
    rw [hrewrite]
    calc
      _ ≤ ∑ i ∈ Finset.range γ.length, |(clampStep y i - clampStep x i) * D i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range γ.length, (clampStep y i - clampStep x i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hw : 0 ≤ clampStep y i - clampStep x i := sub_nonneg.mpr
          (max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right hxy _)))
        have hDi : |D i| ≤ 1 := by
          refine (hf _).trans ?_
          rw [← point_sub, corPointRadius_point]
          exact_mod_cast (corRadius_eq_one_of_adj hk (γ.adj_getVert_succ
            (Finset.mem_range.mp hi))).le
        rw [abs_mul, abs_of_nonneg hw]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hDi hw
      _ ≤ y - x := sum_clampStep_sub_le hxy _
      _ = _ := by dsimp [y, x]; ring
  rw [corPointRadius_eq_max, max_le_iff]
  have hbound (f : Pt 1 →ₗ[ℝ] ℝ) (hf : ∀ x, |f x| ≤ corPointRadius k x) :
      |f (corPathInterpolant γ n t' - corPathInterpolant γ n t)| ≤
        ((γ.length : ℝ) / n.val) * |t' - t| := by
    rcases le_total t t' with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hcoord f hf t t' h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub,
        ← abs_neg (f (corPathInterpolant γ n t' - corPathInterpolant γ n t)), ← map_neg,
        neg_sub]
      exact hcoord f hf t' t h
  exact ⟨hbound _ fun x => le_max_left _ _, hbound _ fun x => le_max_right _ _⟩

private theorem corPathInterpolant_of_scaled_eq {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) (n : ℕ+) (t : ℝ) {i : ℕ} (hi : i ≤ γ.length)
    (ht : γ.length * t / (n.val : ℝ) = i) :
    corPathInterpolant γ n t = point (γ.getVert i) := by
  rw [corPathInterpolant, ht]
  have hsum : (∑ j ∈ Finset.range γ.length,
      (max 0 (min 1 ((i : ℝ) - j))) •
        (point (γ.getVert (j + 1)) - point (γ.getVert j))) =
      ∑ j ∈ Finset.range i, (point (γ.getVert (j + 1)) - point (γ.getVert j)) := by
    calc
      _ = ∑ j ∈ Finset.range i, (max 0 (min 1 ((i : ℝ) - j))) •
            (point (γ.getVert (j + 1)) - point (γ.getVert j)) :=
        (Finset.sum_subset (Finset.range_mono hi) ?_).symm
      _ = _ := Finset.sum_congr rfl ?_
    · intro j _ hj
      have hji : (i : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_gt (fun h =>
        hj (Finset.mem_range.mpr h))
      rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hji)), zero_smul]
    · intro j hj
      have hji : (j : ℝ) + 1 ≤ i := by
        exact_mod_cast (Finset.mem_range.mp hj : j + 1 ≤ i)
      rw [min_eq_left (by linarith : 1 ≤ (i : ℝ) - j), max_eq_right zero_le_one, one_smul]
  rw [hsum, Finset.sum_range_sub (fun j => point (γ.getVert j)), γ.getVert_zero]
  abel

theorem corPathInterpolant_zero {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v) (n : ℕ+) :
    corPathInterpolant γ n 0 = point u := by
  rw [corPathInterpolant_of_scaled_eq γ n 0 (Nat.zero_le _) (by simp), γ.getVert_zero]

theorem corPathInterpolant_getVert {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (n : ℕ+) {i : ℕ} (hi : i ≤ γ.length) :
    corPathInterpolant γ n ((n.val : ℝ) * i / γ.length) = point (γ.getVert i) := by
  apply corPathInterpolant_of_scaled_eq γ n _ hi
  by_cases h : γ.length = 0
  · have hi0 : i = 0 := Nat.eq_zero_of_le_zero (h ▸ hi)
    simp [h, hi0]
  · have hn : (n.val : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hm : (γ.length : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

theorem corPathInterpolant_end {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v) (n : ℕ+) :
    corPathInterpolant γ n n.val = point v := by
  rw [corPathInterpolant_of_scaled_eq γ n n.val le_rfl, γ.getVert_length]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast n.ne_zero)

theorem corPathInterpolant_of_nonpos {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (n : ℕ+) {t : ℝ} (ht : t ≤ 0) : corPathInterpolant γ n t = point u := by
  rw [corPathInterpolant]
  have hscale : γ.length * t / (n.val : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ht)
      (Nat.cast_nonneg _)
  have hz (i : ℕ) : max 0 (min 1 (γ.length * t / (n.val : ℝ) - i)) = 0 :=
    max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (hscale.trans (Nat.cast_nonneg _))))
  simp only [hz, zero_smul, Finset.sum_const_zero, add_zero]

theorem corPathInterpolant_of_end_le {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (n : ℕ+) {t : ℝ} (ht : (n.val : ℝ) ≤ t) : corPathInterpolant γ n t = point v := by
  rw [corPathInterpolant]
  have hn : (0 : ℝ) < n.val := by exact_mod_cast n.pos
  have hscale : (γ.length : ℝ) ≤ γ.length * t / (n.val : ℝ) :=
    (le_div_iff₀ hn).2 (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  have hs : (∑ i ∈ Finset.range γ.length,
      (max 0 (min 1 (γ.length * t / (n.val : ℝ) - i))) •
        (point (γ.getVert (i + 1)) - point (γ.getVert i))) =
      ∑ i ∈ Finset.range γ.length, (point (γ.getVert (i + 1)) - point (γ.getVert i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : (i : ℝ) + 1 ≤ γ.length := by
      exact_mod_cast (Finset.mem_range.mp hi : i + 1 ≤ γ.length)
    rw [min_eq_left (by linarith : 1 ≤ γ.length * t / (n.val : ℝ) - i),
      max_eq_right zero_le_one, one_smul]
  rw [hs, Finset.sum_range_sub (fun j => point (γ.getVert j)), γ.getVert_zero, γ.getVert_length]
  abel

end FPPLattice
