/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Pattern
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! The exponent is normalized by ordered homomorphism densities. -/

@[expose] public section

noncomputable section
open Finset
namespace Apex

open scoped Classical in
/-- Log-density ratios of the loose triangle over hosts of density strictly between 0 and 1. -/
def ratios : Set ℝ :=
  {s | ∃ (n : ℕ) (G : Host n), Uniform 4 G ∧ 0 < density G ∧ density G < 1 ∧
     s = Real.log (triangleDensity G) / Real.log (density G)}

open scoped Classical in
/-- Supremum of the log-density ratios for the loose triangle. -/
def sidorenko : ℝ := sSup ratios

variable {n : ℕ}

open scoped Classical in
/-- Indicator of a labelled four-tuple forming a host edge. -/
def chord (G : Host n) (x y z w : Fin n) : ℝ :=
  if ({x, y, z, w} : Finset (Fin n)) ∈ G then 1 else 0

open scoped Classical in
/-- Weighted two-vertex shadow obtained by summing over the other two labels. -/
def shadow (G : Host n) (x y : Fin n) : ℝ := ∑ z, ∑ w, chord G x y z w

open scoped Classical in
/-- Total weight of the two-vertex shadow. -/
def volume (G : Host n) : ℝ := ∑ x, ∑ y, shadow G x y

open scoped Classical in
/-- Weighted triangle count in the shadow. -/
def trace3 (G : Host n) : ℝ :=
  ∑ x, ∑ y, ∑ z, shadow G x y * shadow G x z * shadow G y z

open scoped Classical in
theorem chord_nonneg (G : Host n) (x y z w : Fin n) : 0 ≤ chord G x y z w := by
  unfold chord
  split <;> norm_num

open scoped Classical in
theorem chord_le_one (G : Host n) (x y z w : Fin n) : chord G x y z w ≤ 1 := by
  unfold chord
  split <;> norm_num

open scoped Classical in
theorem shadow_nonneg (G : Host n) (x y : Fin n) : 0 ≤ shadow G x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => chord_nonneg ..

open scoped Classical in
theorem volume_nonneg (G : Host n) : 0 ≤ volume G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => shadow_nonneg ..

open scoped Classical in
theorem chord_eq (G : Host n) {x y z w u v i j : Fin n}
    (he : ({x, y, z, w} : Finset (Fin n)) = {u, v, i, j}) :
    chord G x y z w = chord G u v i j :=
  congrArg (fun t : Finset (Fin n) => if t ∈ G then 1 else (0 : ℝ)) he

end Apex
