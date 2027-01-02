/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic

/-! # Numerical parameters of the search -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

/-- Remaining parameters: `g` positive axes (possibly no axes),
`n` main growth index, `j : Axis g → ℕ` scale indices, one per axis including zero. -/
abbrev Axis (g : ℕ) := Fin (g + 1)

/-- Exponent of two for the torsion list. -/
def torStage (g n : ℕ) := (200 * (g + 1) + 1) * n

/-- Exponent of two for T. -/
def tStage (g n : ℕ) := 200 * (g + 1) * n

/-- The natural number `4^n`. -/
def Nn (n : ℕ) : ℕ := 4 ^ n
/-- The natural number `Nn n ^ (100 * (g + 1))`. -/
def Tn (g n : ℕ) : ℕ := Nn n ^ (100 * (g + 1))

/-- Real versions, algebraically expressed. -/
def N (n : ℕ) : ℝ := 4 ^ n
/-- The real number `N n ^ (100 * (g + 1))`. -/
def T (g n : ℕ) : ℝ := N n ^ (100 * (g + 1))

/-- Number of labels per positive axis. -/
def cntPos (g n : ℕ) := Tn g n ^ 2 * Nn n

/-- Number of labels. -/
def cnt (g n : ℕ) (i : Axis g) : ℕ :=
  Fin.cases (Tn g n ^ 2 * Nn n ^ 4) (fun _ => cntPos g n) i

/-- Scale multiplier (one axis). -/
def scaleOne (n u : ℕ) : ℝ := (n : ℝ) ^ (4 * (u + 1))

/-- Fraction per axis; axis-zero uses both band and thickness. -/
def vOne {g : ℕ} (n : ℕ) (i : Axis g) (u : ℕ) : ℝ :=
  if i = 0 then (scaleOne n u / N n ^ 2) ^ 2 else scaleOne n u / N n

/-- Band length = thickness. `W` tape width, `d` named color field degree. -/
def ellOne (W d : ℝ) (n u : ℕ) : ℝ :=
  √(W * d) * (scaleOne n u / N n ^ 2)

variable {g : ℕ}

/-- The volume `vOne n i (j i)` on axis `i`. -/
def v (n : ℕ) (j : Axis g → ℕ) (i : Axis g) : ℝ :=
  vOne n i (j i)

/-- The length `ellOne W d n (j 0)` determined by the scale on axis zero. -/
def ell (W d : ℝ) (n : ℕ) (j : Axis g → ℕ) : ℝ :=
  ellOne W d n (j 0)

/-- First moment. -/
def mass (n : ℕ) (j : Axis g → ℕ) : ℝ :=
  (∏ i, v n j i) / (g + 2).factorial

/-- Small simplex norm. -/
def sd (n : ℕ) (j : Axis g → ℕ) : ℝ :=
  √(2 * mass n j / (g + 3 : ℝ))

/-- Lift score divisor Λ. -/
def lam (n : ℕ) (j : Axis g → ℕ) : ℝ :=
  T g n * mass n j / sd n j

/-- The quantity `T g n ^ 2 * (g + 3) / (2 * v n j i)`. -/
def K (n : ℕ) (j : Axis g → ℕ) (i : Axis g) : ℝ :=
  T g n ^ 2 * (g + 3 : ℝ) / (2 * v n j i)

/-- Number of offsets per bin. -/
def grids (g n : ℕ) : ℕ :=
  Tn g n ^ 2 * n ^ 8

/-- The bin width `(1 - 2 / n) / n`. -/
def binWidth (n : ℕ) : ℝ :=
  (1 - 2 / (n : ℝ)) / n

/-- The lower endpoint `b / n * (1 - 1 / n)` of bin `b`. -/
def binL (n b : ℕ) : ℝ :=
  (b : ℝ) / n * (1 - 1 / n)

/-- The upper endpoint of bin `b`: its lower endpoint plus the bin width. -/
def binU (n b : ℕ) : ℝ :=
  binL n b + binWidth n

/-- The `t`-th offset point within bin `b`. -/
def off (g n b t : ℕ) : ℝ :=
  binL n b + ((t : ℝ) + 1) / grids g n * binWidth n

/-- Base used in initial panel for center x. Band starts there plus offset times length. -/
def centerBase (n : ℕ) (x ℓ : ℝ) : ℝ :=
  x - (1 - 1 / (2 * (n : ℝ))) * ℓ

/-- Standardized threshold. -/
def tz (g n : ℕ) (z : ℝ) : ℝ :=
  T g n + z / T g n

end OAI.NumberTheory.BSD.RADCOM.Find
