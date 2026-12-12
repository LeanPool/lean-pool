/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PlaneChainCharts
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Straight rectangular chains

Links centered at equally spaced points have horizontal radius three quarters
of their spacing. Consecutive links overlap, while all other distinct links
are disjoint. The half-spacing covering margin will permit closure refinements.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set

namespace TopologyByExample.PseudoArcChains

/-- The rectangular link at the `i`th lattice position. -/
def rectangleLink (δ η : ℝ) (i : ℕ) : Set (ℝ × ℝ) :=
  Ioo (δ * i - 3 * δ / 4) (δ * i + 3 * δ / 4) ×ˢ Ioo (-η) η

/-- Each straight link is open. -/
theorem isOpen_rectangleLink (δ η : ℝ) (i : ℕ) : IsOpen (rectangleLink δ η i) :=
  isOpen_Ioo.prod isOpen_Ioo

/-- Closing a rectangular link changes its four strict bounds to weak bounds. -/
theorem closure_rectangleLink {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (i : ℕ) :
    closure (rectangleLink δ η i) =
      Icc (δ * i - 3 * δ / 4) (δ * i + 3 * δ / 4) ×ˢ Icc (-η) η := by
  rw [rectangleLink, closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by linarith)]

/-- Rectangular links intersect exactly when their indices are equal or adjacent. -/
theorem rectangleLink_inter_nonempty {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (i j : ℕ) :
    (rectangleLink δ η i ∩ rectangleLink δ η j).Nonempty ↔
      i ≤ j + 1 ∧ j ≤ i + 1 := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hxi, hyi⟩, ⟨hxj, hyj⟩⟩
    constructor
    · by_contra! h
      have hij : (j : ℝ) + 2 ≤ i := by exact_mod_cast h
      have hmul := mul_le_mul_of_nonneg_left hij hδ.le
      dsimp at hxi hxj
      nlinarith [hxi.1, hxj.2]
    · by_contra! h
      have hji : (i : ℝ) + 2 ≤ j := by exact_mod_cast h
      have hmul := mul_le_mul_of_nonneg_left hji hδ.le
      dsimp at hxi hxj
      nlinarith [hxj.1, hxi.2]
  · rintro ⟨hij, hji⟩
    have hij' : (i : ℝ) ≤ j + 1 := by exact_mod_cast hij
    have hji' : (j : ℝ) ≤ i + 1 := by exact_mod_cast hji
    have hm₁ := mul_le_mul_of_nonneg_left hij' hδ.le
    have hm₂ := mul_le_mul_of_nonneg_left hji' hδ.le
    refine ⟨(δ * (i + j) / 2, 0), ?_, ?_⟩ <;>
      constructor <;> constructor <;> dsimp <;> nlinarith

/-- The straight chain with `n + 1` links at spacing `δ` and vertical radius `η`. -/
def rectangleChain (n : ℕ) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) : OpenChain (ℝ × ℝ) where
  length := n + 1
  length_pos := Nat.succ_pos n
  link i := rectangleLink δ η i.val
  isOpen_link i := isOpen_rectangleLink δ η i.val
  inter_nonempty i j := rectangleLink_inter_nonempty hδ hη i.val j.val

/-- A link contains its center. -/
theorem center_mem_rectangleLink {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (i : ℕ) :
    (δ * i, 0) ∈ rectangleLink δ η i := by
  constructor <;> constructor <;> dsimp <;> linarith

/-- A straight chain retains its left endpoint. -/
theorem zero_mem_rectangleChain (n : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (0, 0) ∈ (rectangleChain n δ η hδ hη).support := by
  apply mem_iUnion.mpr
  exact ⟨⟨0, Nat.succ_pos n⟩, by simpa [rectangleChain] using center_mem_rectangleLink hδ hη 0⟩

/-- A straight chain retains its right endpoint. -/
theorem end_mem_rectangleChain (n : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (δ * n, 0) ∈ (rectangleChain n δ η hδ hη).support :=
  mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_self n⟩, center_mem_rectangleLink hδ hη n⟩

/-- A point between the endpoint centers is within half a spacing of a center. -/
theorem exists_nearby_rectangle_center (n : ℕ) {δ x : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Icc (0 : ℝ) (δ * n)) :
    ∃ i : Fin (n + 1), |x - δ * i.val| ≤ δ / 2 := by
  let t := x / δ + 1 / 2
  have ht : 0 ≤ t := by
    have hx₀ := hx.1
    dsimp [t]
    positivity
  have hupper : t < n + 1 := by
    have h : x / δ ≤ n := (div_le_iff₀ hδ).mpr (by nlinarith [hx.2])
    dsimp [t]
    nlinarith
  have hi : ⌊t⌋₊ < n + 1 := (Nat.floor_lt ht).mpr (by exact_mod_cast hupper)
  refine ⟨⟨⌊t⌋₊, hi⟩, ?_⟩
  have h₁ := Nat.floor_le ht
  have h₂ := Nat.lt_floor_add_one t
  have hmul₁ := mul_le_mul_of_nonneg_left h₁ hδ.le
  have hmul₂ := mul_lt_mul_of_pos_left h₂ hδ
  have he : δ * t = x + δ / 2 := by dsimp [t]; field_simp
  apply abs_le.mpr
  constructor <;> dsimp <;> nlinarith

/-- Straight chains cover the rectangle between their first and last centers. -/
theorem rectangle_subset_support (n : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    Icc (0 : ℝ) (δ * n) ×ˢ Ioo (-η) η ⊆ (rectangleChain n δ η hδ hη).support := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨i, hi⟩ := exists_nearby_rectangle_center n hδ hx
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have hi' := abs_le.mp hi
  exact ⟨⟨by dsimp; linarith [hi'.1], by dsimp; linarith [hi'.2]⟩, hy⟩

/-- Straight rectangular chains have a finite explicit mesh bound. -/
theorem rectangleChain_hasMesh (n : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (rectangleChain n δ η hδ hη).HasMesh (2 * δ + 2 * η) := by
  rintro i x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  apply max_lt
  · apply abs_lt.mpr
    constructor <;> linarith [hx₁.1, hx₁.2, hy₁.1, hy₁.2]
  · apply abs_lt.mpr
    constructor <;> linarith [hx₂.1, hx₂.2, hy₂.1, hy₂.2]

end TopologyByExample.PseudoArcChains
