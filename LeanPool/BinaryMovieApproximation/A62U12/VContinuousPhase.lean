/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Algebra.BigOperators.Field
public import LeanPool.BinaryMovieApproximation.A62U12.NUniformClock
public import LeanPool.BinaryMovieApproximation.A62U12.QRefresh

/-! Physical reciprocal phase realization of the positive killed h-transform.
The diagonal subtraction removes virtual self ticks, so the stated maximum
is actual escape, not an assumption about true-jump traffic. -/

@[expose] public section
noncomputable section
namespace A62U12
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem phase_start_normalization (α h : X → ℝ) {p : ℝ} (hp : p ≠ 0)
    (hh : ∑ i, α i * h i = p) :
    ∑ i, α i*h i/p = 1 := by rw [← Finset.sum_div,hh,div_self hp]

theorem harmonic_diagonal (K : X → X → ℝ) (B h : X → ℝ) (rate : ℝ) (i : X)
    (hh : h i ≠ 0) (harm : rate * (act K h i - h i) + B i = h i) :
    (∑ j ∈ Finset.univ.erase i, rate * tilt K h i j) + B i / h i =
    1+rate*(1-K i i) := by
  have hs := Finset.sum_erase_add (s:=Finset.univ) (fun j => K i j*h j) (Finset.mem_univ i)
  have ht : (∑ j ∈ Finset.univ.erase i, rate * tilt K h i j) =
      rate * (∑ j ∈ Finset.univ.erase i, K i j * h j) / h i := by
    rw [Finset.mul_sum,Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; unfold tilt; ring
  rw [ht]; unfold act at harm; field_simp [hh]; nlinarith [congrArg (fun t:ℝ => rate*t) hs]

omit [Fintype X] [DecidableEq X] in
theorem reciprocal_internal (K : X → X → ℝ) (h : X → ℝ) (rate : ℝ)
    (hh : ∀ i, 0 < h i) (hr : 0 < rate) (hsupp : ∀ i j, 0 < K i j ↔ 0 < K j i) (i j : X) :
    0 < rate*tilt K h i j ↔ 0 < rate*tilt K h j i := by
  simp only [mul_pos_iff_of_pos_left hr,tilt,div_pos_iff_of_pos_right (hh _),
    mul_pos_iff_of_pos_right (hh _)]; exact hsupp i j

theorem full_escape_after_refresh {R Y : Type*} [Fintype R] [Fintype Y]
    (K : X → X → ℝ) (B h : X → ℝ) (rate : ℝ) (i : X)
    (hh : h i ≠ 0) (harm : rate * (act K h i - h i) + B i = h i)
    (reg : R → R → ℝ) (ν : R → ℝ) (α : R → Y → ℝ) (δ : ℝ) (r : R)
    (hk : ∀ x, ∑ y, reg x y = 1) (hn : ∑ y, ν y = 1) (ha : ∀ x, ∑ y, α x y = 1) :
    (∑ j ∈ Finset.univ.erase i, rate * tilt K h i j) +
    (∑ r', ∑ y, (B i/h i)*refresh reg ν δ r r'*α r' y) =
    1+rate*(1-K i i) := by
  rw [boundary_rate_exact α reg ν _ _ hk hn ha]; exact harmonic_diagonal K B h rate i hh harm
end A62U12
