/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The Gaussian and reflection factors on an N-page Euclidean book -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}

/-- The Euclidean tangential coordinates along the spine of the book. -/
abbrev Base (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Tangential coordinates together with the real normal coordinate of a page. -/
abbrev Page (d : ℕ) := Base d × ℝ

/-- The real-valued dimension of a complete page, including its normal coordinate. -/
def dim (d : ℕ) : ℝ := d + 1
/-- The threshold parameter `(N - 1)²` for a book with `N` pages. -/
def threshold (N : ℕ) : ℝ := ((N:ℝ)-1)^2
/-- The diagonal reflection factor `1 - 2/N` in the page heat kernel. -/
def reflect (N : ℕ) : ℝ := 1 - 2/(N:ℝ)
/-- The normal separation within a page or across the spine. -/
def gap (same : Bool) (r s : ℝ) := if same then s-r else s+r
/-- The correction to the Gaussian factor determined by whether the page indices agree. -/
def factor (N : ℕ) (same : Bool) (v : ℝ) :=
  if same then 1 - reflect N * exp (-v) else 2/(N:ℝ)
/-- The logarithmic derivative of the matching-page correction. -/
def q (N : ℕ) (v : ℝ) := reflect N / (exp v - reflect N)

/-- The Euclidean heat density at time `t` for squared displacement `D`. -/
def gaussian (d : ℕ) (t D : ℝ) := (4*π*t)^(-(dim d)/2) * exp (-D/(4*t))

/-- The heat kernel in local page coordinates, with a flag for matching page indices. -/
def page (N : ℕ) (same : Bool) (t : ℝ) (x y : Page d) :=
  gaussian d t (‖y.1-x.1‖^2 + gap same x.2 y.2 ^ 2) * factor N same (x.2*y.2/t)

/-- The heat kernel on indexed pages in tangential and normal coordinates. -/
def kernel (t : ℝ) (i : Fin N) (x : Page d) (j : Fin N) (y : Page d) :=
  page N (decide (i = j)) t x y

theorem pages (p : 2 ≤ N) : 2 ≤ (N:ℝ) := by exact_mod_cast p

theorem reflect_bounds (p : 2 ≤ N) : 0 ≤ reflect N ∧ reflect N < 1 := by
  have i : 0 < (N:ℝ) := by linarith [pages p]
  exact ⟨sub_nonneg.mpr ((div_le_one i).mpr (pages p)),sub_lt_self _ (by positivity)⟩

theorem positive (p : 2 ≤ N) (b : 0 ≤ v) : 0 < exp v - reflect N :=
  sub_pos.mpr ((reflect_bounds p).2.trans_le (one_le_exp b))

theorem factor_pos (p : 2 ≤ N) (b : 0 ≤ v) (same : Bool) : 0 < factor N same v := by
  have i : 0 < (N:ℝ) := by linarith [pages p]
  cases same
  · exact div_pos (by norm_num) i
  exact sub_pos.mpr ((mul_le_of_le_one_right (reflect_bounds p).1
    (exp_le_one_iff.mpr (by linarith : -v ≤ 0))).trans_lt (reflect_bounds p).2)

theorem page_pos (p : 2 ≤ N) (h : 0 < t) (same : Bool)
    {x y : Page d} (a : 0 ≤ x.2) (b : 0 ≤ y.2) : 0 < page N same t x y := by
  exact mul_pos (by unfold gaussian;positivity)
    (factor_pos p (div_nonneg (mul_nonneg a b) h.le) _)

theorem factor_zero (N : ℕ) (same : Bool) : factor N same 0 = 2/(N:ℝ) := by
  cases same <;> simp [factor,reflect]

theorem spine (N : ℕ) (t : ℝ) {x y : Page d} (b : x.2 = 0 ∨ y.2 = 0) :
    page N true t x y = page N false t x y := by
  rcases b with b|b <;> simp [page,b,gap,factor_zero]

end
end LiYau.Book
