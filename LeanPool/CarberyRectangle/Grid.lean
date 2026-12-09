/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Realization of an ordered incidence matrix by open squares

This module realizes the marked cells as open squares and turns bounds on index spans into
rectangle area bounds in *Nontrivial bounds for Carbery's rectangle problem*,
[Section 3](https://hexagonmath.org/pdf/2611.01444v1#page=3).

Matrix indices start at zero. The span of two indices counts both endpoint intervals,
even when they coincide. -/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Carbery.Grid

variable {N : ℕ}

/-- Number of intervals from index `i` to index `j`, including both. -/
def span (i j : ℕ) : ℕ := max i j - min i j + 1

/-- The open interval at the given grid index. -/
def band (i : Fin N) : Set ℝ :=
  Ioo ((i.val : ℝ) / N) (((i.val : ℝ) + 1) / N)

/-- The product of the two open intervals indexed by a grid cell. -/
def cell (p : Fin N × Fin N) : Set (ℝ × ℝ) := band p.1 ×ˢ band p.2

/-- The union of the open squares indexed by marked entries. -/
def region (S : Finset (Fin N × Fin N)) : Set (ℝ × ℝ) := ⋃ p : S, cell p.val

theorem isOpen_region (S : Finset (Fin N × Fin N)) : IsOpen (region S) :=
  isOpen_iUnion fun _ ↦ isOpen_Ioo.prod isOpen_Ioo

private theorem band_bounds (hN : 0 < N) {i : Fin N} {x : ℝ} (hx : x ∈ band i) :
    (i.val : ℝ) < x * N ∧ x * N < i.val + 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨(div_lt_iff₀ hn).mp hx.1, (lt_div_iff₀ hn).mp hx.2⟩

/-- A point in two grid bands determines the same index in both. -/
theorem band_unique (hN : 0 < N) {i j : Fin N} {x : ℝ}
    (hi : x ∈ band i) (hj : x ∈ band j) : i = j := by
  obtain ⟨hi₁, hi₂⟩ := band_bounds hN hi
  obtain ⟨hj₁, hj₂⟩ := band_bounds hN hj
  have hij : i.val < j.val + 1 := by exact_mod_cast hi₁.trans hj₂
  have hji : j.val < i.val + 1 := by exact_mod_cast hj₁.trans hi₂
  exact Fin.ext (by omega)

/-- Each band lies in the open unit interval. -/
theorem band_subset (hN : 0 < N) (i : Fin N) : band i ⊆ Ioo 0 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  intro x hx
  exact ⟨lt_of_le_of_lt (by positivity : 0 ≤ (i.val : ℝ) / N) hx.1,
    lt_of_lt_of_le hx.2 ((div_le_iff₀ hn).2 (by linarith))⟩

theorem region_subset (hN : 0 < N) (S : Finset (Fin N × Fin N)) :
    region S ⊆ Ioo 0 1 ×ˢ Ioo 0 1 := by
  intro z hz
  obtain ⟨p, hp⟩ := mem_iUnion.mp hz
  exact ⟨band_subset hN _ hp.1, band_subset hN _ hp.2⟩

theorem region_nonempty (hN : 0 < N) {S : Finset (Fin N × Fin N)} (hS : S.Nonempty) :
    (region S).Nonempty := by
  obtain ⟨p, hp⟩ := hS
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hex (i : Fin N) : (band i).Nonempty :=
    nonempty_Ioo.mpr ((div_lt_div_iff_of_pos_right hn).mpr (by linarith))
  obtain ⟨x, hx⟩ := hex p.1
  obtain ⟨y, hy⟩ := hex p.2
  exact ⟨(x, y), mem_iUnion.mpr ⟨⟨p, hp⟩, hx, hy⟩⟩

/-- Each marked entry contributes exactly one square of area `1/N²`. -/
theorem volume_region (hN : 0 < N) (S : Finset (Fin N × Fin N)) :
    (volume (region S)).toReal = (S.card : ℝ) / (N : ℝ) ^ 2 := by
  classical
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : Pairwise (fun p q : S ↦ Disjoint (cell p.val) (cell q.val)) := by
    intro p q hpq
    apply Set.disjoint_left.mpr
    intro z hzp hzq
    exact hpq (Subtype.ext (Prod.ext (band_unique hN hzp.1 hzq.1)
      (band_unique hN hzp.2 hzq.2)))
  have ha (i : Fin N) : volume.real (band i) = 1 / N := by
    rw [band, Real.volume_real_Ioo_of_le (by gcongr; linarith)]
    ring
  have hc (p : S) : volume.real (cell p.val) = 1 / (N : ℝ) ^ 2 := by
    rw [cell, Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod, ha, ha]
    ring
  change volume.real (⋃ p : S, cell p.val) = _
  rw [measureReal_iUnion_fintype hd (fun _ ↦ (isOpen_Ioo.prod isOpen_Ioo).measurableSet)
    (fun p ↦ by
      rw [cell, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
      simp only [band, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

private theorem scaled_width (hN : 0 < N) {i j : Fin N} {x y : ℝ}
    (hx : x ∈ band i) (hy : y ∈ band j) : |x - y| * N ≤ span i.val j.val := by
  have hn : (0 : ℝ) ≤ N := by positivity
  obtain ⟨hx₀, hx₁⟩ := band_bounds hN hx
  obtain ⟨hy₀, hy₁⟩ := band_bounds hN hy
  rw [show |x - y| * (N : ℝ) = |x * N - y * N| by
    rw [← sub_mul, abs_mul, abs_of_nonneg hn], abs_le]
  have hmin : min i.val j.val ≤ max i.val j.val :=
    (min_le_left _ _).trans (le_max_left _ _)
  have hi₀ : ((min i.val j.val : ℕ) : ℝ) ≤ i.val := by exact_mod_cast min_le_left _ _
  have hi₁ : (i.val : ℝ) ≤ (max i.val j.val : ℕ) := by exact_mod_cast le_max_left _ _
  have hj₀ : ((min i.val j.val : ℕ) : ℝ) ≤ j.val := by exact_mod_cast min_le_right _ _
  have hj₁ : (j.val : ℝ) ≤ (max i.val j.val : ℕ) := by exact_mod_cast le_max_right _ _
  simp only [span, Nat.cast_add, Nat.cast_sub hmin, Nat.cast_one]
  constructor <;> linarith

/-- The inclusive span bound on four matrix entries controls the area of
every axis - parallel rectangle in the union, including degenerate rectangles. -/
theorem scaled_area_le {B : ℝ} (hN : 0 < N) {S : Finset (Fin N × Fin N)}
    (hS : ∀ i k j l : Fin N, (i, j) ∈ S → (k, j) ∈ S → (k, l) ∈ S → (i, l) ∈ S →
      (span i.val k.val : ℝ) * (span j.val l.val : ℝ) ≤ B)
    {x₁ x₂ y₁ y₂ : ℝ}
    (h : {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ region S) :
    (|x₁ - x₂| * |y₁ - y₂|) * (N : ℝ) ^ 2 ≤ B := by
  classical
  have mem {x y : ℝ} (hxy : (x, y) ∈ region S) :
      ∃ i j : Fin N, (i, j) ∈ S ∧ x ∈ band i ∧ y ∈ band j := by
    obtain ⟨p, hp⟩ := mem_iUnion.mp hxy
    exact ⟨p.val.1, p.val.2, p.property, hp.1, hp.2⟩
  obtain ⟨i, j, hij, hx₁, hy₁⟩ := mem (h (show (x₁, y₁) ∈ _ by simp))
  obtain ⟨k, j', hkj, hx₂, hy₁'⟩ := mem (h (show (x₂, y₁) ∈ _ by simp))
  obtain ⟨k', l, hkl, hx₂', hy₂⟩ := mem (h (show (x₂, y₂) ∈ _ by simp))
  obtain ⟨i', l', hil, hx₁', hy₂'⟩ := mem (h (show (x₁, y₂) ∈ _ by simp))
  obtain rfl := band_unique hN hy₁ hy₁'
  obtain rfl := band_unique hN hx₂ hx₂'
  obtain rfl := band_unique hN hx₁ hx₁'
  obtain rfl := band_unique hN hy₂ hy₂'
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hw := mul_le_mul (scaled_width hN hx₁ hx₂) (scaled_width hN hy₁ hy₂)
    (mul_nonneg (abs_nonneg _) hn.le) (Nat.cast_nonneg _)
  calc
    _ = (|x₁ - x₂| * N) * (|y₁ - y₂| * N) := by ring
    _ ≤ _ := hw
    _ ≤ _ := hS i k j l hij hkj hkl hil

/-- Area bound for an inclusive span product bounded by the order of the grid. -/
theorem area_le (hN : 0 < N) {S : Finset (Fin N × Fin N)}
    (hS : ∀ i k j l : Fin N, (i, j) ∈ S → (k, j) ∈ S → (k, l) ∈ S → (i, l) ∈ S →
      span i.val k.val * span j.val l.val ≤ N)
    {x₁ x₂ y₁ y₂ : ℝ}
    (h : {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ region S) :
    |x₁ - x₂| * |y₁ - y₂| ≤ 1 / (N : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hb := scaled_area_le (B := (N : ℝ)) hN (fun i k j l a b c d ↦ by
    exact_mod_cast hS i k j l a b c d) h
  apply (le_div_iff₀ hn).2
  rw [pow_two, ← mul_assoc] at hb
  exact (mul_le_mul_iff_left₀ hn).mp (by simpa using hb)

end Carbery.Grid
