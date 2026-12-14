/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Common.Bernstein
public import LeanPool.Heilbronn.Common.CertNotation

/-! # A Bernstein certificate for the occupied lower ear

The polynomials `H₁ = Lb²K₁ + (3/1024)E₀` and `H₂ = Lb²K₂` in the variables `b = var 0`,
`r = var 1`, `u = var 2`, with the endpoint `q₀ = s/b` (branch `-`) or `q₀ = 3s` (branch `+`),
`s = 8/73`, written structurally with the denominators `b`, `L = 1 - r` cleared: `bδ = b·δ`,
`bc = b·c`, `LM = L·M = gL - sw`, and `b²F_B, b²F_R, b²F_C`. The eleven theorems `row1`–`row11`
check by `bernsteinBoxCheck` that `-H₁` or `-H₂` is positive on a box of `(b, r, u)`; on each
branch the boxes cover `r ∈ [7/10, 9/10]`, `u ∈ [0, 3/16]`, with `b ∈ [1/5, 1/3]` on branch `-`
and `b ∈ [1/3, 4/11]` on branch `+`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Nine.UnbalancedEarBernstein

open Heilbronn.Cert Heilbronn.Cert.Expr

/-! ### The polynomials -/

/-- The certificate variable b. -/
def eb : Expr := v 0
/-- The certificate variable r. -/
def er : Expr := v 1
/-- The certificate variable u. -/
def eu : Expr := v 2
/-- The fixed doubled-area threshold for the ear exclusion. -/
def es : Expr := k (8 / 73)
/-- The complementary width 1 - b. -/
def ew : Expr := 1 - eb
/-- The complementary length 1 - r. -/
def eL : Expr := 1 - er
/-- The geometric slack r - b - (1 - b)u. -/
def eg : Expr := er - eb - ew * eu
/-- The expression Lg - s(1 - b) occurring in the substituted inequalities. -/
def eLM : Expr := eg * eL - es * ew

/-- `b·δ` and `b·c` on branch `-` (`q = s/b`). -/
def bdM : Expr := eb * eb * eu + (eb - es) * (er - eb)
/-- The product b·c on the branch q = s/b. -/
def bcM : Expr := eb - es * ew
/-- `b·δ` and `b·c` on branch `+` (`q = 3s`). -/
def bdP : Expr := eb * (eb * eu + k (49 / 73) * (er - eb))
/-- The product b·c on the branch q = 3s. -/
def bcP : Expr := eb * (1 - k (24 / 73) * ew)

/-- The scaled B term for the branch with area parameter b·δ. -/
def bFB (bd : Expr) : Expr := k (-8 / 73) * eb * bd
/-- The scaled R term for the branch with area parameter b·δ. -/
def bFR (bd : Expr) : Expr := bd * (bd - k (24 / 73) * eb)
/-- The scaled C term computed from b·δ and b·c. -/
def bFC (bd bc : Expr) : Expr := (bd - k (16 / 73) * eb) * bc - es * eb * (bd + eb * eg)

/-- The residual polynomial used as a correction in H₁. -/
def eE0 : Expr := (eg - k (16 / 73)) * eLM - k (64 / 5329) * eL

/-- The first ear obstruction polynomial in the scaled branch parameters. -/
def eH1 (bd bc : Expr) : Expr :=
  (eLM * (eg - es) - k (64 / 5329) * eL) * bFC bd bc + es * eLM * bFR bd +
    k (64 / 5329) * eL * bFB bd + k (3 / 1024) * eE0

/-- The second ear obstruction polynomial in the scaled branch parameters. -/
def eH2 (bd bc : Expr) : Expr :=
  (eg - es) * (es * eL * bFB bd + eLM * bFR bd) + es * (eLM + es * eL) * bFC bd bc

/-- `-H₁` and `-H₂` on both branches: the certified signs are `-H > 0`. -/
def nH1M : Expr := 0 - eH1 bdM bcM
/-- The sign certificate target -H₂ on the branch q = s/b. -/
def nH2M : Expr := 0 - eH2 bdM bcM
/-- The sign certificate target -H₁ on the branch q = 3s. -/
def nH1P : Expr := 0 - eH1 bdP bcP
/-- The sign certificate target -H₂ on the branch q = 3s. -/
def nH2P : Expr := 0 - eH2 bdP bcP

/-! ### The eleven rows -/

theorem row1 : bernsteinBoxCheck nH1M [(1 / 5, 1 / 3), (7 / 10, 4 / 5), (0, 3 / 32)] [5, 4, 3]
    3224550 = true := by decide +kernel

theorem row2 : bernsteinBoxCheck nH1M [(1 / 5, 1 / 3), (7 / 10, 4 / 5), (3 / 32, 3 / 16)] [5, 4, 3]
    413076 = true := by decide +kernel

theorem row3 : bernsteinBoxCheck nH1M [(1 / 5, 1 / 3), (4 / 5, 33 / 40), (0, 3 / 64)] [5, 4, 3]
    3614646 = true := by decide +kernel

theorem row4 : bernsteinBoxCheck nH1M [(1 / 5, 1 / 3), (33 / 40, 17 / 20), (0, 3 / 64)] [5, 4, 3]
    1983267 = true := by decide +kernel

theorem row5 : bernsteinBoxCheck nH1M [(1 / 5, 1 / 3), (4 / 5, 17 / 20), (3 / 64, 3 / 32)]
    [5, 4, 3] 1439036 = true := by decide +kernel

theorem row6 : bernsteinBoxCheck nH1M [(1 / 5, 1 / 3), (4 / 5, 17 / 20), (3 / 32, 3 / 16)]
    [5, 4, 3] 351848 = true := by decide +kernel

theorem row7 : bernsteinBoxCheck nH1M [(1 / 5, 1 / 3), (17 / 20, 9 / 10), (0, 3 / 16)] [5, 4, 3]
    486594 = true := by decide +kernel

theorem row8 : bernsteinBoxCheck nH2M [(1 / 5, 1 / 3), (7 / 10, 9 / 10), (0, 3 / 16)] [6, 5, 4]
    177533 = true := by decide +kernel

theorem row9 : bernsteinBoxCheck nH1P [(1 / 3, 4 / 11), (7 / 10, 4 / 5), (0, 3 / 16)] [6, 4, 3]
    2703813 = true := by decide +kernel

theorem row10 : bernsteinBoxCheck nH1P [(1 / 3, 4 / 11), (4 / 5, 9 / 10), (0, 3 / 16)] [6, 4, 3]
    841173 = true := by decide +kernel

theorem row11 : bernsteinBoxCheck nH2P [(1 / 3, 4 / 11), (7 / 10, 9 / 10), (0, 3 / 16)] [6, 5, 4]
    129369 = true := by decide +kernel

/-! ### Soundness on a box of `(b, r, u)` -/

/-- The point `(b, r, u)` as a valuation of `var 0, var 1, var 2`. -/
def pt (b r u : ℝ) : ℕ → ℝ := fun i => if i = 0 then b else if i = 1 then r else u

theorem box3 {e : Expr} {l0 h0 l1 h1 l2 h2 : ℚ} {ns : List ℕ} {M : ℕ}
    (h : bernsteinBoxCheck e [(l0, h0), (l1, h1), (l2, h2)] ns M = true) {b r u : ℝ}
    (hb : (l0 : ℝ) ≤ b ∧ b ≤ h0) (hr : (l1 : ℝ) ≤ r ∧ r ≤ h1) (hu : (l2 : ℝ) ≤ u ∧ u ≤ h2) :
    0 < e.eval (pt b r u) := by
  apply bernsteinBoxCheck_sound h
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · simpa [pt] using hb
  · simpa [pt] using hr
  · simpa [pt] using hu

end Heilbronn.Nine.UnbalancedEarBernstein
