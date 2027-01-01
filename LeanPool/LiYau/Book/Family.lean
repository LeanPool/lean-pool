/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.AcrossSpaces
public import LeanPool.LiYau.Book.Theorem

/-! # A family with a sharp common time coefficient

Vary the number of pages, the dimension and the scale. The lower bound
is tested on just one member, taken at arbitrarily large scales.
-/

@[expose] public section

open Set MeasureTheory LiYau.ScaleTest
namespace LiYau.Book
noncomputable section

/-- The scale test for the book with the given number of pages and dimension. -/
def bookTest (N d : ℕ) [NeZero N] (n : 2 ≤ N) (R : ℝ) (r : 0 < R) : ScaleTest where
  X := Point N d
  F := Space N d
  μ := μ N d
  D := form N d
  h := dirichlet N d
  d := dominant N d
  m := intrinsic N d
  p := heat
  K := isKernel d n
  R := R
  pos := r

/-- Two or three pages, each a ray or a half-plane. -/
def sample : Set ScaleTest.{0,0} :=
  {q | ∃ (N d : ℕ) (_n : NeZero N) (a : 2 ≤ N), N ≤ 3 ∧ d ≤ 1 ∧
    ∃ (R : ℝ) (r : 0 < R), q = @bookTest N d _n a R r}

theorem sample_bound : ∀ q ∈ sample, q.AtLY 10 4 := by
  rintro _ ⟨N,d,n,a,b,c,R,r,rfl⟩
  have e : threshold N ≤ 4 := by
    interval_cases N <;> norm_num [threshold]
  have z : cost d N 4 ≤ 10 := by
    unfold cost dim
    have h : (N : ℝ) ≤ 3 := by exact_mod_cast b
    have j : (d : ℝ) ≤ 1 := by exact_mod_cast c
    linarith
  change (dirichlet N d).HasLY (dominant N d) heat 10 (10/R^2) 4
  intro t ht x
  filter_upwards [(sharp d a e).1 t ht x] with y hy
  exact hy.trans (add_le_add (add_le_add le_rfl (by positivity))
    (div_le_div_of_nonneg_right z ht.le))

theorem sample_optimal :
    IsLeast {δ : ℝ | ∃ A > 0, ∀ q ∈ sample, q.AtLY A δ} 4 := by
  refine ⟨⟨10,by norm_num,sample_bound⟩,?_⟩
  rintro δ ⟨A,a,h⟩
  have n : 2 ≤ (3:ℕ) := by decide
  have k := isKernel 1 n
  have u : (dirichlet 3 1).HasLY (dominant 3 1) heat A 0 δ := by
    apply (k.LY_all_scales (dirichlet 3 1) (dominant 3 1) (intrinsic 3 1) a).mp
    intro R r
    exact h (bookTest 3 1 n R r) ⟨3,1,inferInstance,n,le_rfl,le_rfl,R,r,rfl⟩
  have w : (((3:ℕ):ℝ)-1)^2 ≤ δ := (form_optimal 1 n).2 ⟨A,u⟩
  norm_num at w
  exact w

theorem sample_uniform :
    WithDoubling sample First ∧ WithDoubling sample Elliptic ∧
    ∃ C δ, 0 < C ∧ 1 ≤ δ ∧ ∀ q ∈ sample, q.AtLocal C δ ∧ q.AtWeak C δ ∧ q.AtKernel C δ := by
  have l : LY sample := ⟨10,4,by norm_num,by norm_num,sample_bound⟩
  exact ⟨first_of_LY l, (Main.CD_family sample).1.mp l, joint l⟩

end
end LiYau.Book
