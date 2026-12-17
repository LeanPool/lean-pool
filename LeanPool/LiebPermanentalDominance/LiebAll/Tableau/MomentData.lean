/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.RateNat

/-! # Shape inputs for the short-character calculation -/

public section

namespace Lieb.Tableau
namespace Machine

/-- Each rational input is a numerator and a denominator. -/
structure Data where
  /-- The first order covered by these shape estimates. -/
  lo : ℕ
  /-- The last order covered by these shape estimates. -/
  hi : ℕ
  /-- The upper endpoint of the normalized content support. -/
  a : ℕ × ℕ
  /-- The upper bound on the normalized second content moment used to bound the transition measure. -/
  U : ℕ × ℕ
  /-- The upper estimate for the first moment on the support. -/
  first : ℕ × ℕ
  /-- The last-moment bound used in the finite-support calculation. -/
  last : ℕ × ℕ

/-- Shape estimates on one order and height interval. -/
structure Data.Spec {n : ℕ} (d : Data) (p : Nat.Partition n) : Prop where
  lower : d.lo ≤ n
  upper : n ≤ d.hi
  width : (((YoungDiagram.ofPartition p).rowLen 0 - 1 : ℕ) : ℝ) ≤ ratio d.a * Real.sqrt (n : ℝ)
  square : contentSq p ≤ ratio d.U * (n : ℝ)^2
  linear : 2 * (contentSum p : ℝ) ≤ ratio d.first * n * Real.sqrt (n : ℝ)
  linear_lower : ratio d.last * n * Real.sqrt (n : ℝ) ≤ 2 * (contentSum p : ℝ)

end Machine

end Lieb.Tableau
