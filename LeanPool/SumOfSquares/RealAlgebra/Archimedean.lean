/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.RealAlgebra.QuadraticModule
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Archimedean preorderings of the polynomial ring

* `Subsemiring.exists_sub_sum_sq_mem_of_mul_eq`: let `T` be a subsemiring of `ℝ[x₁, …, xₙ]`
  containing every square, and `p = N₀ - ∑ i, X i ^ 2`. If `s p = 1 + t` for some `s, t ∈ T`, then
  `N - ∑ i, X i ^ 2 ∈ T` for some real `N`: `T` is Archimedean.

This is the algebraic step of Berr and Wörmann's proof of Schmüdgen's theorem (compact sets have
Archimedean preorderings), as in Schweighofer's lecture notes, Theorem 4.3.5, there with
`s = 1 + t'`. **Proof.** `T' = {a + p b | a, b ∈ T}` is a quadratic module containing `p`, so it
is Archimedean (`AddSubmonoid.IsQuadraticModule.exists_sub_mem_of_sub_sum_sq_mem`), and
`s T' ⊆ T`, as `s (a + p b) = s a + (1 + t) b`. With `M - s ∈ T'`: `s (M - s) ∈ T`, which bounds
`s` in `T`: `K - s = s (M - s) + (s - (M + 1)/2)² ∈ T` for `K = ((M + 1)/2)²`. With
`M' - p r ∈ T'`, `r = ∑ i, X i ^ 2`, and `M' ≥ 0` (enlarged if needed):
`s (M' - p r) = M' s - (1 + t) r ∈ T`, so `K M' - (1 + t) r = M' (K - s) + s (M' - p r) ∈ T` and
`K M' - r = (K M' - (1 + t) r) + t r ∈ T`.
-/

@[expose] public section

open MvPolynomial

namespace Subsemiring

section Archimedean

variable {R : Type*} [CommRing R]

/-- The elements `a + p b` with `a, b ∈ T`. -/
private def addMul (T : Subsemiring R) (p : R) : AddSubmonoid R where
  carrier := {x | ∃ a ∈ T, ∃ b ∈ T, x = a + p * b}
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    exact ⟨a₁ + a₂, T.add_mem ha₁ ha₂, b₁ + b₂, T.add_mem hb₁ hb₂, by ring⟩
  zero_mem' := ⟨0, T.zero_mem, 0, T.zero_mem, by ring⟩

variable {T : Subsemiring R}

private theorem isQuadraticModule_addMul (hT : ∀ a, a * a ∈ T) (p : R) :
    (addMul T p).IsQuadraticModule where
  one_mem := ⟨1, T.one_mem, 0, T.zero_mem, by ring⟩
  mul_self_mul_mem {c _} := by
    rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨c * c * a, T.mul_mem (hT c) ha, c * c * b, T.mul_mem (hT c) hb, by ring⟩

/-- `s (a + p b) = s a + (1 + t) b`. -/
private theorem mul_mem_of_mem_addMul {p s t x : R} (hs : s ∈ T) (ht : t ∈ T)
    (h : s * p = 1 + t) (hx : x ∈ addMul T p) : s * x ∈ T := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have e : s * (a + p * b) = s * a + (1 + t) * b := by linear_combination b * h
  rw [e]
  exact T.add_mem (T.mul_mem hs ha) (T.mul_mem (T.add_mem T.one_mem ht) hb)

variable [Algebra ℝ R]

private theorem algebraMap_mem_of_nonneg (hT : ∀ a, a * a ∈ T) {c : ℝ} (hc : 0 ≤ c) :
    algebraMap ℝ R c ∈ T := by
  have := hT (algebraMap ℝ R √c)
  rwa [← map_mul, Real.mul_self_sqrt hc] at this

/-- `a² - s = s (2a - 1 - s) + (s - a)²`. -/
private theorem algebraMap_mul_self_sub_mem (hT : ∀ a, a * a ∈ T) {s : R} {a : ℝ}
    (h : s * (algebraMap ℝ R (2 * a - 1) - s) ∈ T) : algebraMap ℝ R (a * a) - s ∈ T := by
  have e : algebraMap ℝ R (a * a) - s = s * (algebraMap ℝ R (2 * a - 1) - s) +
      (s - algebraMap ℝ R a) * (s - algebraMap ℝ R a) := by
    rw [map_mul, map_sub, map_mul, map_ofNat, map_one]; ring
  rw [e]
  exact T.add_mem h (hT _)

/-- The argument of the theorem in a commutative `ℝ`-algebra: if `{a + p b | a, b ∈ T}` is
Archimedean and `s p = 1 + t`, then every `r ∈ T` has `N - r ∈ T` for a real `N`. -/
private theorem exists_algebraMap_sub_mem (hT : ∀ a, a * a ∈ T) {p r s t : R} (hs : s ∈ T)
    (ht : t ∈ T) (h : s * p = 1 + t) (hr : r ∈ T)
    (harch : ∀ x, ∃ N : ℝ, algebraMap ℝ R N - x ∈ addMul T p) :
    ∃ N : ℝ, algebraMap ℝ R N - r ∈ T := by
  obtain ⟨M, hM⟩ := harch s
  have hK := algebraMap_mul_self_sub_mem hT (a := (M + 1) / 2)
    (mul_mem_of_mem_addMul hs ht h (by rwa [show 2 * ((M + 1) / 2) - 1 = M by ring]))
  obtain ⟨M', a, ha, b, hb, e⟩ := harch (p * r)
  have h₁ : algebraMap ℝ R (max M' 0) - p * r ∈ addMul T p :=
    ⟨algebraMap ℝ R (max M' 0 - M') + a,
      T.add_mem (algebraMap_mem_of_nonneg hT (sub_nonneg.2 (le_max_left _ _))) ha, b, hb,
      by rw [map_sub]; linear_combination e⟩
  refine ⟨(M + 1) / 2 * ((M + 1) / 2) * max M' 0, ?_⟩
  have e' : algebraMap ℝ R ((M + 1) / 2 * ((M + 1) / 2) * max M' 0) - r =
      algebraMap ℝ R (max M' 0) * (algebraMap ℝ R ((M + 1) / 2 * ((M + 1) / 2)) - s) +
        s * (algebraMap ℝ R (max M' 0) - p * r) + t * r := by
    rw [map_mul _ _ (max M' 0)]; linear_combination r * h
  rw [e']
  exact T.add_mem (T.add_mem (T.mul_mem (algebraMap_mem_of_nonneg hT (le_max_right _ _)) hK)
    (mul_mem_of_mem_addMul hs ht h h₁)) (T.mul_mem ht hr)

end Archimedean

/-- A subsemiring of `ℝ[x]` containing every square, with `s (N₀ - ‖x‖²) = 1 + t` for some of its
elements `s` and `t`, is Archimedean: it contains `N - ‖x‖²` for some real `N`. -/
theorem exists_sub_sum_sq_mem_of_mul_eq {σ : Type*} [Fintype σ]
    {T : Subsemiring (MvPolynomial σ ℝ)} (hT : ∀ a, a * a ∈ T) {N₀ : ℝ}
    {s t : MvPolynomial σ ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (h : s * (C N₀ - ∑ i, X i ^ 2) = 1 + t) :
    ∃ N : ℝ, C N - ∑ i, X i ^ 2 ∈ T := by
  have harch := (isQuadraticModule_addMul hT (C N₀ - ∑ i, X i ^ 2)).exists_sub_mem_of_sub_sum_sq_mem
    ⟨0, T.zero_mem, 1, T.one_mem, by ring⟩
  have hr : ∑ i, X i ^ 2 ∈ T := T.sum_mem fun i _ ↦ by rw [sq]; exact hT _
  obtain ⟨N, hN⟩ := exists_algebraMap_sub_mem hT hs ht h hr harch
  exact ⟨N, by rwa [MvPolynomial.algebraMap_eq] at hN⟩

end Subsemiring
