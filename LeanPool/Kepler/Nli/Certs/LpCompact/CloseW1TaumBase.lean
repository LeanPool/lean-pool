/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Shared

/-! # Shared helpers for Wave W1 Taum closure -/

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Assembly (lpIneqStatement_051 lpIneqStatement_117 lpIneqStatement_059
  lpIneqStatement_116 lpIneqStatement_107 lpIneqStatement_097 lpIneqStatement_069)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Filter
open scoped BigOperators Topology


/-! ## 0. Shared Wide-Box `deltaY` / `upsX` / `twoEulerAY` / `t_k` & Monotonicity Wrappers -/

/-- Tetrahedral score plus a multiple of the dihedral angle. -/
noncomputable abbrev taumCombo (a y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  taum y1 y2 y3 y4 y5 y6 + a * dihY y1 y2 y3 y4 y5 y6


theorem fin6_val (x : Fin 6 → ℝ) :
    x ⟨0, by decide⟩ = x 0 ∧ x ⟨1, by decide⟩ = x 1 ∧ x ⟨2, by decide⟩ = x 2 ∧
    x ⟨3, by decide⟩ = x 3 ∧ x ⟨4, by decide⟩ = x 4 ∧ x ⟨5, by decide⟩ = x 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fourth partial derivative of the tetrahedral determinant evaluated at integer coordinates. -/
def d4Int (u1 u2 u3 u4 u5 u6 : Int) : Int :=
  -u1 * u1 + u1 * u2 + u1 * u3 - 2 * u1 * u4 + u1 * u5 + u1 * u6 -
    u2 * u3 + u2 * u5 + u3 * u6 - u5 * u6

/-- Integer form of the fourth determinant derivative with its concave quadratic term replaced
by its tangent at `m`. -/
def d4TanInt (m u1 u2 u3 u4 u5 u6 : Int) : Int :=
  -2 * m * u1 + m * m + u1 * u2 + u1 * u3 - 2 * u1 * u4 + u1 * u5 + u1 * u6 -
    u2 * u3 + u2 * u5 + u3 * u6 - u5 * u6

/-- Check a strict lower bound on the fourth determinant derivative at all integer box corners. -/
def d4CornersGt (c a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Int) : Bool :=
  [a1, b1].all fun u1 => [a2, b2].all fun u2 => [a3, b3].all fun u3 =>
  [a4, b4].all fun u4 => [a5, b5].all fun u5 => [a6, b6].all fun u6 =>
    decide (c < d4Int u1 u2 u3 u4 u5 u6)

/-- Check a strict upper bound on the tangent polynomial at all integer box corners. -/
def d4CornersLt (c m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Int) : Bool :=
  [a1, b1].all fun u1 => [a2, b2].all fun u2 => [a3, b3].all fun u3 =>
  [a4, b4].all fun u4 => [a5, b5].all fun u5 => [a6, b6].all fun u6 =>
    decide (d4TanInt m u1 u2 u3 u4 u5 u6 < c)

lemma affine_gt_of_ends {A B a b x : ℝ} (hlo : a ≤ x) (hhi : x ≤ b)
    (ha : 0 < A * a + B) (hb : 0 < A * b + B) : 0 < A * x + B := by
  by_cases hA : 0 ≤ A
  · nlinarith
  · nlinarith

lemma concave_quad_gt_of_ends {B C a b x : ℝ} (hlo : a ≤ x) (hhi : x ≤ b)
    (ha : 0 < -(a * a) + B * a + C) (hb : 0 < -(b * b) + B * b + C) :
    0 < -(x * x) + B * x + C := by
  have h0 : 0 ≤ (x - a) * (b - x) := mul_nonneg (by linarith) (by linarith)
  by_cases hab : a = b
  · subst hab; have : x = a := by linarith
    subst this; exact ha
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (by linarith) hab)
    have hlin : 0 < (b - x) * (-(a * a) + B * a + C) + (x - a) * (-(b * b) + B * b + C) := by
      by_cases hxa : x = a
      · subst hxa; nlinarith
      · have : 0 < x - a := sub_pos.mpr (lt_of_le_of_ne (by linarith) (Ne.symm hxa))
        nlinarith
    have hid : (b - a) * (-(x * x) + B * x + C) =
        (b - x) * (-(a * a) + B * a + C) + (x - a) * (-(b * b) + B * b + C) + (b - a) * ((x - a) *
          (b - x)) := by ring
    nlinarith

theorem deltaX4_gt_of_corners {S : ℝ} (hS : 0 < S) {c : ℝ} {cI a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 :
  Int}
    (hc : c * (S * S) = (cI : ℝ))
    (hchk : d4CornersGt cI a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : (a1 : ℝ) ≤ x1 * S ∧ x1 * S ≤ (b1 : ℝ)) (h2 : (a2 : ℝ) ≤ x2 * S ∧ x2 * S ≤ (b2 : ℝ))
    (h3 : (a3 : ℝ) ≤ x3 * S ∧ x3 * S ≤ (b3 : ℝ)) (h4 : (a4 : ℝ) ≤ x4 * S ∧ x4 * S ≤ (b4 : ℝ))
    (h5 : (a5 : ℝ) ≤ x5 * S ∧ x5 * S ≤ (b5 : ℝ)) (h6 : (a6 : ℝ) ≤ x6 * S ∧ x6 * S ≤ (b6 : ℝ)) :
    c < deltaX4 x1 x2 x3 x4 x5 x6 := by
  have hpt : ∀ u1 ∈ ([a1, b1] : List Int), ∀ u2 ∈ ([a2, b2] : List Int), ∀ u3 ∈ ([a3, b3] : List
    Int),
      ∀ u4 ∈ ([a4, b4] : List Int), ∀ u5 ∈ ([a5, b5] : List Int), ∀ u6 ∈ ([a6, b6] : List Int),
      (cI : ℝ) < deltaX4 (u1 : ℝ) (u2 : ℝ) (u3 : ℝ) (u4 : ℝ) (u5 : ℝ) (u6 : ℝ) := by
    intro u1 hu1 u2 hu2 u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have hd := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hchk u1 hu1) u2 hu2) u3 hu3) u4 hu4) u5 hu5) u6 hu6
    have hi : cI < d4Int u1 u2 u3 u4 u5 u6 := of_decide_eq_true hd
    have hr : (cI : ℝ) < ((d4Int u1 u2 u3 u4 u5 u6 : Int) : ℝ) := Int.cast_lt.mpr hi
    unfold d4Int at hr; push_cast at hr; unfold deltaX4; linarith
  have hS2 : 0 < S * S := mul_pos hS hS
  suffices hscaled : (cI : ℝ) < deltaX4 (x1 * S) (x2 * S) (x3 * S) (x4 * S) (x5 * S) (x6 * S) by
    have hhom : deltaX4 (x1 * S) (x2 * S) (x3 * S) (x4 * S) (x5 * S) (x6 * S) = (S * S) * deltaX4 x1
      x2 x3 x4 x5 x6 := by
      unfold deltaX4; ring
    nlinarith
  have s1 : ∀ u2 ∈ ([a2, b2] : List Int), ∀ u3 ∈ ([a3, b3] : List Int), ∀ u4 ∈ ([a4, b4] : List
    Int),
      ∀ u5 ∈ ([a5, b5] : List Int), ∀ u6 ∈ ([a6, b6] : List Int),
      0 < deltaX4 (x1 * S) (u2 : ℝ) (u3 : ℝ) (u4 : ℝ) (u5 : ℝ) (u6 : ℝ) - (cI : ℝ) := by
    intro u2 hu2 u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have ha := hpt a1 (by simp) u2 hu2 u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have hb := hpt b1 (by simp) u2 hu2 u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have hc1 := concave_quad_gt_of_ends (B := (u2 : ℝ) + u3 - 2 * u4 + u5 + u6)
      (C := -(u2 : ℝ) * u3 + u2 * u5 + u3 * u6 - u5 * u6 - cI) h1.1 h1.2
      (by unfold deltaX4 at ha; linarith) (by unfold deltaX4 at hb; linarith)
    unfold deltaX4; linarith
  have s2 : ∀ u3 ∈ ([a3, b3] : List Int), ∀ u4 ∈ ([a4, b4] : List Int), ∀ u5 ∈ ([a5, b5] : List
    Int),
      ∀ u6 ∈ ([a6, b6] : List Int),
      0 < deltaX4 (x1 * S) (x2 * S) (u3 : ℝ) (u4 : ℝ) (u5 : ℝ) (u6 : ℝ) - (cI : ℝ) := by
    intro u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have ha := s1 a2 (by simp) u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have hb := s1 b2 (by simp) u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have := affine_gt_of_ends (A := x1 * S - u3 + u5)
      (B := -(x1 * S) * (x1 * S) + (x1 * S) * (u3 - 2 * u4 + u5 + u6) + u3 * u6 - u5 * u6 - cI) h2.1
        h2.2
      (by unfold deltaX4 at ha; linarith) (by unfold deltaX4 at hb; linarith)
    unfold deltaX4; linarith
  have s3 : ∀ u4 ∈ ([a4, b4] : List Int), ∀ u5 ∈ ([a5, b5] : List Int), ∀ u6 ∈ ([a6, b6] : List
    Int),
      0 < deltaX4 (x1 * S) (x2 * S) (x3 * S) (u4 : ℝ) (u5 : ℝ) (u6 : ℝ) - (cI : ℝ) := by
    intro u4 hu4 u5 hu5 u6 hu6
    have ha := s2 a3 (by simp) u4 hu4 u5 hu5 u6 hu6
    have hb := s2 b3 (by simp) u4 hu4 u5 hu5 u6 hu6
    have := affine_gt_of_ends (A := x1 * S - x2 * S + u6)
      (B := -(x1 * S) * (x1 * S) + (x1 * S) * (x2 * S - 2 * u4 + u5 + u6) + (x2 * S) * u5 - u5 * u6
        - cI) h3.1 h3.2
      (by unfold deltaX4 at ha; linarith) (by unfold deltaX4 at hb; linarith)
    unfold deltaX4; linarith
  have s4 : ∀ u5 ∈ ([a5, b5] : List Int), ∀ u6 ∈ ([a6, b6] : List Int),
      0 < deltaX4 (x1 * S) (x2 * S) (x3 * S) (x4 * S) (u5 : ℝ) (u6 : ℝ) - (cI : ℝ) := by
    intro u5 hu5 u6 hu6
    have ha := s3 a4 (by simp) u5 hu5 u6 hu6
    have hb := s3 b4 (by simp) u5 hu5 u6 hu6
    have := affine_gt_of_ends (A := -2 * (x1 * S))
      (B := -(x1 * S) * (x1 * S) + (x1 * S) * (x2 * S + x3 * S + u5 + u6) - (x2 * S) * (x3 * S) +
        (x2 * S) * u5 + (x3 * S) * u6 - u5 * u6 - cI) h4.1 h4.2
      (by unfold deltaX4 at ha; linarith) (by unfold deltaX4 at hb; linarith)
    unfold deltaX4; linarith
  have s5 : ∀ u6 ∈ ([a6, b6] : List Int),
      0 < deltaX4 (x1 * S) (x2 * S) (x3 * S) (x4 * S) (x5 * S) (u6 : ℝ) - (cI : ℝ) := by
    intro u6 hu6
    have ha := s4 a5 (by simp) u6 hu6
    have hb := s4 b5 (by simp) u6 hu6
    have := affine_gt_of_ends (A := x1 * S + x2 * S - u6)
      (B := -(x1 * S) * (x1 * S) + (x1 * S) * (x2 * S + x3 * S - 2 * (x4 * S) + u6) - (x2 * S) * (x3
        * S) + (x3 * S) * u6 - cI) h5.1 h5.2
      (by unfold deltaX4 at ha; linarith) (by unfold deltaX4 at hb; linarith)
    unfold deltaX4; linarith
  have ha := s5 a6 (by simp); have hb := s5 b6 (by simp)
  have hfin := affine_gt_of_ends (A := x1 * S + x3 * S - x5 * S)
    (B := -(x1 * S) * (x1 * S) + (x1 * S) * (x2 * S + x3 * S - 2 * (x4 * S) + x5 * S) - (x2 * S) *
      (x3 * S) + (x2 * S) * (x5 * S) - cI) h6.1 h6.2
    (by unfold deltaX4 at ha; linarith) (by unfold deltaX4 at hb; linarith)
  unfold deltaX4; linarith

theorem deltaX4_lt_of_corners {S : ℝ} (hS : 0 < S) {c : ℝ} {cI m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6
  : Int}
    (hc : c * (S * S) = (cI : ℝ))
    (hchk : d4CornersLt cI m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : (a1 : ℝ) ≤ x1 * S ∧ x1 * S ≤ (b1 : ℝ)) (h2 : (a2 : ℝ) ≤ x2 * S ∧ x2 * S ≤ (b2 : ℝ))
    (h3 : (a3 : ℝ) ≤ x3 * S ∧ x3 * S ≤ (b3 : ℝ)) (h4 : (a4 : ℝ) ≤ x4 * S ∧ x4 * S ≤ (b4 : ℝ))
    (h5 : (a5 : ℝ) ≤ x5 * S ∧ x5 * S ≤ (b5 : ℝ)) (h6 : (a6 : ℝ) ≤ x6 * S ∧ x6 * S ≤ (b6 : ℝ)) :
    deltaX4 x1 x2 x3 x4 x5 x6 < c := by
  let L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun u1 u2 u3 u4 u5 u6 =>
    -2 * (m : ℝ) * u1 + (m : ℝ) * (m : ℝ) + u1 * u2 + u1 * u3 - 2 * u1 * u4 + u1 * u5 + u1 * u6 -
      u2 * u3 + u2 * u5 + u3 * u6 - u5 * u6
  have hpt : ∀ u1 ∈ ([a1, b1] : List Int), ∀ u2 ∈ ([a2, b2] : List Int), ∀ u3 ∈ ([a3, b3] : List
    Int),
      ∀ u4 ∈ ([a4, b4] : List Int), ∀ u5 ∈ ([a5, b5] : List Int), ∀ u6 ∈ ([a6, b6] : List Int),
      0 < (cI : ℝ) - L (u1 : ℝ) (u2 : ℝ) (u3 : ℝ) (u4 : ℝ) (u5 : ℝ) (u6 : ℝ) := by
    intro u1 hu1 u2 hu2 u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have hd := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hchk u1 hu1) u2 hu2) u3 hu3) u4 hu4) u5 hu5) u6 hu6
    have hi : d4TanInt m u1 u2 u3 u4 u5 u6 < cI := of_decide_eq_true hd
    have hr : ((d4TanInt m u1 u2 u3 u4 u5 u6 : Int) : ℝ) < (cI : ℝ) := Int.cast_lt.mpr hi
    unfold d4TanInt at hr; push_cast at hr; dsimp only [L]; linarith
  have hS2 : 0 < S * S := mul_pos hS hS
  suffices hscaled : 0 < (cI : ℝ) - L (x1 * S) (x2 * S) (x3 * S) (x4 * S) (x5 * S) (x6 * S) by
    have htan : deltaX4 (x1 * S) (x2 * S) (x3 * S) (x4 * S) (x5 * S) (x6 * S) ≤
        L (x1 * S) (x2 * S) (x3 * S) (x4 * S) (x5 * S) (x6 * S) := by
      have : 0 ≤ (x1 * S - (m : ℝ)) * (x1 * S - (m : ℝ)) := mul_self_nonneg _
      unfold deltaX4; dsimp only [L]; linarith
    have hhom : deltaX4 (x1 * S) (x2 * S) (x3 * S) (x4 * S) (x5 * S) (x6 * S) = (S * S) * deltaX4 x1
      x2 x3 x4 x5 x6 := by
      unfold deltaX4; ring
    nlinarith
  have s1 : ∀ u2 ∈ ([a2, b2] : List Int), ∀ u3 ∈ ([a3, b3] : List Int), ∀ u4 ∈ ([a4, b4] : List
    Int),
      ∀ u5 ∈ ([a5, b5] : List Int), ∀ u6 ∈ ([a6, b6] : List Int),
      0 < (cI : ℝ) - L (x1 * S) (u2 : ℝ) (u3 : ℝ) (u4 : ℝ) (u5 : ℝ) (u6 : ℝ) := by
    intro u2 hu2 u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have ha := hpt a1 (by simp) u2 hu2 u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have hb := hpt b1 (by simp) u2 hu2 u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have := affine_gt_of_ends (A := 2 * (m : ℝ) - u2 - u3 + 2 * u4 - u5 - u6)
      (B := (cI : ℝ) - (m : ℝ) * (m : ℝ) + (u2 : ℝ) * u3 - u2 * u5 - u3 * u6 + u5 * u6) h1.1 h1.2
      (by dsimp only [L] at ha; linarith) (by dsimp only [L] at hb; linarith)
    dsimp only [L]; linarith
  have s2 : ∀ u3 ∈ ([a3, b3] : List Int), ∀ u4 ∈ ([a4, b4] : List Int), ∀ u5 ∈ ([a5, b5] : List
    Int),
      ∀ u6 ∈ ([a6, b6] : List Int),
      0 < (cI : ℝ) - L (x1 * S) (x2 * S) (u3 : ℝ) (u4 : ℝ) (u5 : ℝ) (u6 : ℝ) := by
    intro u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have ha := s1 a2 (by simp) u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have hb := s1 b2 (by simp) u3 hu3 u4 hu4 u5 hu5 u6 hu6
    have := affine_gt_of_ends (A := -(x1 * S) + u3 - u5)
      (B := (cI : ℝ) + 2 * (m : ℝ) * (x1 * S) - (m : ℝ) * (m : ℝ) - (x1 * S) * (u3 - 2 * u4 + u5 +
        u6) - u3 * u6 + u5 * u6) h2.1 h2.2
      (by dsimp only [L] at ha; linarith) (by dsimp only [L] at hb; linarith)
    dsimp only [L]; linarith
  have s3 : ∀ u4 ∈ ([a4, b4] : List Int), ∀ u5 ∈ ([a5, b5] : List Int), ∀ u6 ∈ ([a6, b6] : List
    Int),
      0 < (cI : ℝ) - L (x1 * S) (x2 * S) (x3 * S) (u4 : ℝ) (u5 : ℝ) (u6 : ℝ) := by
    intro u4 hu4 u5 hu5 u6 hu6
    have ha := s2 a3 (by simp) u4 hu4 u5 hu5 u6 hu6
    have hb := s2 b3 (by simp) u4 hu4 u5 hu5 u6 hu6
    have := affine_gt_of_ends (A := -(x1 * S) + x2 * S - u6)
      (B := (cI : ℝ) + 2 * (m : ℝ) * (x1 * S) - (m : ℝ) * (m : ℝ) - (x1 * S) * (x2 * S - 2 * u4 + u5
        + u6) - (x2 * S) * u5 + u5 * u6) h3.1 h3.2
      (by dsimp only [L] at ha; linarith) (by dsimp only [L] at hb; linarith)
    dsimp only [L]; linarith
  have s4 : ∀ u5 ∈ ([a5, b5] : List Int), ∀ u6 ∈ ([a6, b6] : List Int),
      0 < (cI : ℝ) - L (x1 * S) (x2 * S) (x3 * S) (x4 * S) (u5 : ℝ) (u6 : ℝ) := by
    intro u5 hu5 u6 hu6
    have ha := s3 a4 (by simp) u5 hu5 u6 hu6
    have hb := s3 b4 (by simp) u5 hu5 u6 hu6
    have := affine_gt_of_ends (A := 2 * (x1 * S))
      (B := (cI : ℝ) + 2 * (m : ℝ) * (x1 * S) - (m : ℝ) * (m : ℝ) - (x1 * S) * (x2 * S + x3 * S + u5
        + u6) + (x2 * S) * (x3 * S) - (x2 * S) * u5 - (x3 * S) * u6 + u5 * u6) h4.1 h4.2
      (by dsimp only [L] at ha; linarith) (by dsimp only [L] at hb; linarith)
    dsimp only [L]; linarith
  have s5 : ∀ u6 ∈ ([a6, b6] : List Int),
      0 < (cI : ℝ) - L (x1 * S) (x2 * S) (x3 * S) (x4 * S) (x5 * S) (u6 : ℝ) := by
    intro u6 hu6
    have ha := s4 a5 (by simp) u6 hu6
    have hb := s4 b5 (by simp) u6 hu6
    have := affine_gt_of_ends (A := -(x1 * S) - x2 * S + u6)
      (B := (cI : ℝ) + 2 * (m : ℝ) * (x1 * S) - (m : ℝ) * (m : ℝ) - (x1 * S) * (x2 * S + x3 * S - 2
        * (x4 * S) + u6) + (x2 * S) * (x3 * S) - (x3 * S) * u6) h5.1 h5.2
      (by dsimp only [L] at ha; linarith) (by dsimp only [L] at hb; linarith)
    dsimp only [L]; linarith
  have ha := s5 a6 (by simp); have hb := s5 b6 (by simp)
  have := affine_gt_of_ends (A := -(x1 * S) - x3 * S + x5 * S)
    (B := (cI : ℝ) + 2 * (m : ℝ) * (x1 * S) - (m : ℝ) * (m : ℝ) - (x1 * S) * (x2 * S + x3 * S - 2 *
      (x4 * S) + x5 * S) + (x2 * S) * (x3 * S) - (x2 * S) * (x5 * S)) h6.1 h6.2
    (by dsimp only [L] at ha; linarith) (by dsimp only [L] at hb; linarith)
  dsimp only [L]; linarith

theorem tc_mono_y4 (a y1 y2 y3 p q y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hD : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 c y5 y6)
    (hU : ∀ c ∈ Set.Icc p q, 0 < upsX (y2 * y2) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Icc p q, 0 < num1 (rho y1 + a) (rho y2) (rho y3)
      (xrr y2 y3 c) (xrr y1 y3 y5) (xrr y1 y2 y6)) :
    taumCombo a y1 y2 y3 p y5 y6 ≤ taumCombo a y1 y2 y3 q y5 y6 :=
  taumCombo_monoOn_y4 a y1 y2 y3 p q y5 y6 hy1 hy2 hy3 hp hpq
    (fun c hc => ⟨hD c hc, hU c hc⟩) (fun c hc => hnum c (Set.Ioo_subset_Icc_self hc))
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

theorem tc_mono_y5 (a y1 y2 y3 y4 p q y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hD : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 c y6)
    (hU : ∀ c ∈ Set.Icc p q, 0 < upsX (y1 * y1) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Icc p q, 0 < num1 (rho y2) (rho y3) (rho y1 + a)
      (xrr y1 y3 c) (xrr y1 y2 y6) (xrr y2 y3 y4)) :
    taumCombo a y1 y2 y3 y4 p y6 ≤ taumCombo a y1 y2 y3 y4 q y6 :=
  taumCombo_monoOn_y5 a y1 y2 y3 y4 p q y6 hy1 hy2 hy3 hp hpq
    (fun c hc => ⟨hD c hc, hU c hc⟩) (fun c hc => hnum c (Set.Ioo_subset_Icc_self hc))
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

theorem tc_mono_y6 (a y1 y2 y3 y4 y5 p q : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hD : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 y5 c)
    (hU : ∀ c ∈ Set.Icc p q, 0 < upsX (y1 * y1) (y2 * y2) (c * c))
    (hnum : ∀ c ∈ Set.Icc p q, 0 < num1 (rho y3) (rho y1 + a) (rho y2)
      (xrr y1 y2 c) (xrr y2 y3 y4) (xrr y1 y3 y5)) :
    taumCombo a y1 y2 y3 y4 y5 p ≤ taumCombo a y1 y2 y3 y4 y5 q :=
  taumCombo_monoOn_y6 a y1 y2 y3 y4 y5 p q hy1 hy2 hy3 hp hpq
    (fun c hc => ⟨hD c hc, hU c hc⟩) (fun c hc => hnum c (Set.Ioo_subset_Icc_self hc))
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

theorem tc_anti_y4 (a y1 y2 y3 p q y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hD : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 c y5 y6)
    (hU : ∀ c ∈ Set.Icc p q, 0 < upsX (y2 * y2) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Icc p q, num1 (rho y1 + a) (rho y2) (rho y3)
      (xrr y2 y3 c) (xrr y1 y3 y5) (xrr y1 y2 y6) < 0) :
    taumCombo a y1 y2 y3 q y5 y6 ≤ taumCombo a y1 y2 y3 p y5 y6 :=
  taumCombo_antiOn_y4 a y1 y2 y3 p q y5 y6 hy1 hy2 hy3 hp hpq
    (fun c hc => ⟨hD c hc, hU c hc⟩) (fun c hc => hnum c (Set.Ioo_subset_Icc_self hc))
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

theorem tc_anti_y5 (a y1 y2 y3 y4 p q y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hD : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 c y6)
    (hU : ∀ c ∈ Set.Icc p q, 0 < upsX (y1 * y1) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Icc p q, num1 (rho y2) (rho y3) (rho y1 + a)
      (xrr y1 y3 c) (xrr y1 y2 y6) (xrr y2 y3 y4) < 0) :
    taumCombo a y1 y2 y3 y4 q y6 ≤ taumCombo a y1 y2 y3 y4 p y6 :=
  taumCombo_antiOn_y5 a y1 y2 y3 y4 p q y6 hy1 hy2 hy3 hp hpq
    (fun c hc => ⟨hD c hc, hU c hc⟩) (fun c hc => hnum c (Set.Ioo_subset_Icc_self hc))
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

theorem tc_mono_y1 (a p q y2 y3 y4 y5 y6 : ℝ)
    (hp : 0 < p) (hy2 : 0 < y2) (hy3 : 0 < y3) (hpq : p ≤ q)
    (hD : ∀ c ∈ Set.Icc p q, 0 < deltaY c y2 y3 y4 y5 y6)
    (hU1 : ∀ c ∈ Set.Icc p q, 0 < upsX (c * c) (y2 * y2) (y6 * y6))
    (hU2 : ∀ c ∈ Set.Icc p q, 0 < upsX (c * c) (y3 * y3) (y5 * y5))
    (hpos : ∀ c ∈ Set.Icc p q, 0 < dirtyDerivSlot 0 a c y2 y3 y4 y5 y6) :
    taumCombo a p y2 y3 y4 y5 y6 ≤ taumCombo a q y2 y3 y4 y5 y6 :=
  taumCombo_monoOn_y1_alg a p q y2 y3 y4 y5 y6 hy2 hy3 hp
    (fun c hc => ⟨hD c hc, hU1 c hc, hU2 c hc⟩) hpos
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

theorem tc_anti_y1 (a p q y2 y3 y4 y5 y6 : ℝ)
    (hp : 0 < p) (hy2 : 0 < y2) (hy3 : 0 < y3) (hpq : p ≤ q)
    (hD : ∀ c ∈ Set.Icc p q, 0 < deltaY c y2 y3 y4 y5 y6)
    (hU1 : ∀ c ∈ Set.Icc p q, 0 < upsX (c * c) (y2 * y2) (y6 * y6))
    (hU2 : ∀ c ∈ Set.Icc p q, 0 < upsX (c * c) (y3 * y3) (y5 * y5))
    (hneg : ∀ c ∈ Set.Icc p q, dirtyDerivSlot 0 a c y2 y3 y4 y5 y6 ≤ 0) :
    taumCombo a q y2 y3 y4 y5 y6 ≤ taumCombo a p y2 y3 y4 y5 y6 :=
  taumCombo_antiOn_y1_alg a p q y2 y3 y4 y5 y6 hy2 hy3 hp
    (fun c hc => ⟨hD c hc, hU1 c hc, hU2 c hc⟩) hneg
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

theorem tc_mono_y2 (a y1 p q y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hp : 0 < p) (hy3 : 0 < y3) (hpq : p ≤ q)
    (hD : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 c y3 y4 y5 y6)
    (hU1 : ∀ c ∈ Set.Icc p q, 0 < upsX (c * c) (y3 * y3) (y4 * y4))
    (hU2 : ∀ c ∈ Set.Icc p q, 0 < upsX (c * c) (y1 * y1) (y6 * y6))
    (hpos : ∀ c ∈ Set.Icc p q, 0 < dirtyDerivSlot 1 a y1 c y3 y4 y5 y6) :
    taumCombo a y1 p y3 y4 y5 y6 ≤ taumCombo a y1 q y3 y4 y5 y6 :=
  taumCombo_monoOn_y2 a y1 p q y3 y4 y5 y6 hy1 hy3 hp
    (fun c hc => ⟨hD c hc, hU1 c hc, by have := hU2 c hc; unfold upsX at this ⊢; linarith⟩) hpos
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

theorem tc_anti_y2 (a y1 p q y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hp : 0 < p) (hy3 : 0 < y3) (hpq : p ≤ q)
    (hD : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 c y3 y4 y5 y6)
    (hU1 : ∀ c ∈ Set.Icc p q, 0 < upsX (c * c) (y3 * y3) (y4 * y4))
    (hU2 : ∀ c ∈ Set.Icc p q, 0 < upsX (c * c) (y1 * y1) (y6 * y6))
    (hneg : ∀ c ∈ Set.Icc p q, dirtyDerivSlot 1 a y1 c y3 y4 y5 y6 ≤ 0) :
    taumCombo a y1 q y3 y4 y5 y6 ≤ taumCombo a y1 p y3 y4 y5 y6 :=
  taumCombo_antiOn_y2 a y1 p q y3 y4 y5 y6 hy1 hy3 hp
    (fun c hc => ⟨hD c hc, hU1 c hc, by have := hU2 c hc; unfold upsX at this ⊢; linarith⟩) hneg
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

theorem tc_mono_y3 (a y1 y2 p q y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hp : 0 < p) (hpq : p ≤ q)
    (hD : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 c y4 y5 y6)
    (hU1 : ∀ c ∈ Set.Icc p q, 0 < upsX (c * c) (y1 * y1) (y5 * y5))
    (hU2 : ∀ c ∈ Set.Icc p q, 0 < upsX (c * c) (y2 * y2) (y4 * y4))
    (hpos : ∀ c ∈ Set.Icc p q, 0 < dirtyDerivSlot 2 a y1 y2 c y4 y5 y6) :
    taumCombo a y1 y2 p y4 y5 y6 ≤ taumCombo a y1 y2 q y4 y5 y6 :=
  taumCombo_monoOn_y3 a y1 y2 p q y4 y5 y6 hy1 hy2 hp
    (fun c hc => by
      refine ⟨hD c hc, ?_, ?_⟩
      · have h := hU1 c hc
        unfold upsX at h ⊢
        linarith
      · have h := hU2 c hc
        unfold upsX at h ⊢
        linarith) hpos
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

theorem tl_mono_y5 (cLin y1 y2 y3 y4 p q y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hD : ∀ c ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 c y6)
    (hU : ∀ c ∈ Set.Icc p q, 0 < upsX (y1 * y1) (y3 * y3) (c * c))
    (hpos : ∀ c ∈ Set.Icc p q, 0 ≤ cleanDerivLinTarget 1 false cLin 0 (vec6 y1 y2 y3 y4 c y6)) :
    taum y1 y2 y3 y4 p y6 + cLin * p ≤ taum y1 y2 y3 y4 q y6 + cLin * q :=
  taumLin_monoOn_y5 cLin y1 y2 y3 y4 p q y6 hy1 hy2 hy3 hp
    (fun c hc => ⟨hD c hc, hU c hc⟩) hpos
    (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

theorem deltaY_pos_y5_wide {a1 a2 a3 a4 a5 a6 : ℝ}
    (b1 : 2 ≤ a1 ∧ a1 ≤ 63 / 25) (b2 : 2 ≤ a2 ∧ a2 ≤ 63 / 25) (b3 : 2 ≤ a3 ∧ a3 ≤ 63 / 25)
    (b4 : 2 ≤ a4 ∧ a4 ≤ 63 / 25) (b5 : 2 ≤ a5 ∧ a5 ≤ 3) (b6 : 2 ≤ a6 ∧ a6 ≤ 63 / 25) :
    0 < deltaY a1 a2 a3 a4 a5 a6 := by
  have := deltaY_pos_252_30_4 b2 b3 b1 b5 b6 b4
  have he : deltaY a2 a3 a1 a5 a6 a4 = deltaY a1 a2 a3 a4 a5 a6 := by unfold deltaY deltaX; ring
  linarith

theorem eulerAux_y4_wide {x : Fin 6 → ℝ}
    (b0 : 2 ≤ x 0 ∧ x 0 ≤ 63 / 25) (b1 : 2 ≤ x 1 ∧ x 1 ≤ 63 / 25) (b2 : 2 ≤ x 2 ∧ x 2 ≤ 63 / 25)
    (b3 : 2 ≤ x 3 ∧ x 3 ≤ 3) (b4 : 2 ≤ x 4 ∧ x 4 ≤ 63 / 25) (b5 : 2 ≤ x 5 ∧ x 5 ≤ 63 / 25) :
    0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ∧ 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
    0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ∧ 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x
      5) :=
  ⟨upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
   upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
   upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
   twoEulerAY_pos_wide b0 b1 b2 b3 ⟨b4.1, by linarith [b4.2]⟩ ⟨b5.1, by linarith [b5.2]⟩⟩

theorem eulerAux_y5_wide {x : Fin 6 → ℝ}
    (b0 : 2 ≤ x 0 ∧ x 0 ≤ 63 / 25) (b1 : 2 ≤ x 1 ∧ x 1 ≤ 63 / 25) (b2 : 2 ≤ x 2 ∧ x 2 ≤ 63 / 25)
    (b3 : 2 ≤ x 3 ∧ x 3 ≤ 63 / 25) (b4 : 2 ≤ x 4 ∧ x 4 ≤ 3) (b5 : 2 ≤ x 5 ∧ x 5 ≤ 63 / 25) :
    0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ∧ 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
    0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ∧ 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x
      5) :=
  ⟨upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
   upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
   upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
   by have := twoEulerAY_pos_wide b1 b2 b0 b4 ⟨b5.1, by linarith [b5.2]⟩ ⟨b3.1, by linarith [b3.2]⟩
      have he : twoEulerAY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) = twoEulerAY (x 0) (x 1) (x 2) (x 3)
        (x 4) (x 5) := by
        unfold twoEulerAY; ring
      linarith⟩

theorem t_lt_one_of_d4_pos {d4 y D : ℝ} (hy : 0 < y) (hD : 0 < D) (hd4 : 0 < d4) :
    -d4 * (y * (Real.sqrt D * 2))⁻¹ < 1 := by
  have hsd := Real.sqrt_pos.mpr hD
  exact t_lt_one_of_d4_ge_neg hy hD (by nlinarith)

theorem neg_one_lt_t_of_d4_neg {d4 y D : ℝ} (hy : 0 < y) (hD : 0 < D) (hd4 : d4 < 0) :
    -1 < -d4 * (y * (Real.sqrt D * 2))⁻¹ := by
  have hsd := Real.sqrt_pos.mpr hD
  exact neg_one_lt_t_of_d4_lt hy hD (by nlinarith)

end Kepler.Nli.LpCompact.CloseW1
