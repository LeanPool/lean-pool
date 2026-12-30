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

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.IsRealClosed.Real
public import LeanPool.SumOfSquares.Calculus
public import LeanPool.SumOfSquares.RealAlgebra.Transfer
public import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# Artin's theorem (Hilbert's 17th problem)

* **Artin's theorem** (`SoS.exists_ne_zero_isSumSq_mul_self_mul`, and `SoS.Derives.artin` as a
  proof from no hypotheses): a polynomial `f` in finitely many indeterminates that is nonnegative
  on `ℝⁿ` is a sum of squares of rational functions: `h² f` is a sum of squares of polynomials
  for some nonzero polynomial `h`.

**Proof.** This formalization adapts Artin's argument [Art27] using Tarski transfer [Tar51].
A sum of squares `s` in the rational function field `K = ℝ(x)` clears to a sum of squares of
polynomials: `b² s = t` for a nonzero polynomial `b` and a sum of squares
`t` of polynomials. So `-1` is not a sum of squares in `K` (`-b² = t` fails at a real point where
`b ≠ 0`), and the sums of squares of `K` form a preordering. If `f` is not one of them, adjoining
`-f` gives a preordering (TauCeti's `Subsemiring.IsPreordering.isPreordering_adjoin`), which
orders `K` with `f < 0` (`Subsemiring.IsPreordering.exists_linearOrder`). In this ordered field,
the point `(ξ, z)` with `ξ = (xᵢ)ᵢ` and `z = -1 / f(ξ)` has `z ≥ 0` and `f(ξ) z + 1 = 0`, so by
Tarski's transfer principle (`IsRealClosed.exists_eval_of_exists_eval₂`) there is a real point
`(x, z)` with `z ≥ 0` and `f(x) z + 1 = 0`, impossible as `f(x) ≥ 0`. So `f` is a sum of squares
in `K`, and `b² f = t` for a nonzero polynomial `b` and a sum of squares `t` of polynomials.

## References

* [Lau09] M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*, in
  Emerging Applications of Algebraic Geometry, IMA Vol. Math. Appl. 149, Springer (2009).
* [Art27] E. Artin, *Über die Zerlegung definiter Funktionen in Quadrate*, Abh. Math. Sem. Univ.
  Hamburg 5 (1927).
* [Tar51] A. Tarski, *A Decision Method for Elementary Algebra and Geometry*, RAND R-109 (1951).
-/

@[expose] public section

namespace SoS

open MvPolynomial

namespace Artin

/-- Clearing denominators: for a sum of squares `s` of a fraction field of a domain `D`, `b² s`
is a sum of squares of elements of `D` for some nonzero `b ∈ D`. -/
private theorem exists_isSumSq_of_isSumSq {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {s : K} (hs : IsSumSq s) :
    ∃ b : D, b ≠ 0 ∧ ∃ t : D, IsSumSq t ∧
      algebraMap D K t = algebraMap D K b * algebraMap D K b * s := by
  induction hs with
  | zero => exact ⟨1, one_ne_zero, 0, IsSumSq.zero, by simp⟩
  | sq_add a _ ih =>
    obtain ⟨b, hb, t, ht, e⟩ := ih
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := D) a
    have hv' : algebraMap D K v ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D K)).2 (nonZeroDivisors.ne_zero hv)
    refine ⟨b * v, mul_ne_zero hb (nonZeroDivisors.ne_zero hv), b * u * (b * u) + v * v * t,
      IsSumSq.sq_add _ ((IsSumSq.mul_self v).mul ht), ?_⟩
    simp only [map_add, map_mul, e]
    field_simp

/-- The field of real rational functions is formally real: `-1 = s` with `s` a sum of squares
clears to `-b² = t` with `t` a sum of squares of polynomials, false where `b ≠ 0`. -/
private theorem isSemireal_fractionRing (σ : Type*) :
    IsSemireal (FractionRing (MvPolynomial σ ℝ)) where
  one_add_ne_zero_of_isSumSq := fun {s} hs h ↦ by
    obtain ⟨b, hb, t, ht, e⟩ := exists_isSumSq_of_isSumSq (D := MvPolynomial σ ℝ) hs
    have ht' : t = -(b * b) := IsFractionRing.injective (MvPolynomial σ ℝ) (FractionRing _) (by
      rw [e, eq_neg_of_add_eq_zero_right h]
      simp)
    obtain ⟨x, hx⟩ : ∃ x, eval x b ≠ 0 := by
      by_contra! hx
      exact hb (MvPolynomial.funext fun x ↦ by simp [hx x])
    have h0 := (ht.map (eval x)).nonneg
    rw [ht', map_neg, map_mul] at h0
    exact hx (mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _)))

variable {σ : Type*} [Finite σ]

/-- A polynomial nonnegative on `ℝⁿ` is a sum of squares in the field of rational functions. -/
private theorem isSumSq_algebraMap {f : MvPolynomial σ ℝ} (hf : ∀ x, 0 ≤ eval x f) :
    IsSumSq (algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ)) f) := by
  let K := FractionRing (MvPolynomial σ ℝ)
  let ψ := algebraMap (MvPolynomial σ ℝ) K
  have : IsSemireal K := isSemireal_fractionRing σ
  by_contra hns
  have hP := Subsemiring.IsPreordering.sumSq (R := K)
  have ha : -(-ψ f) ∉ Subsemiring.sumSq K := by rwa [neg_neg, Subsemiring.mem_sumSq]
  obtain ⟨o, ho, hnn⟩ := (hP.isPreordering_adjoin ha).exists_linearOrder
  let := o
  have hneg : ψ f < 0 := by
    refine lt_of_le_of_ne (neg_nonneg.1 (hnn _ (hP.self_mem_adjoin _))) fun h ↦ hns ?_
    rw [show algebraMap _ _ f = ψ f from rfl, h]
    exact IsSumSq.zero
  -- the point `(ξ, z)` of `K`, with `ξ = (xᵢ)ᵢ` and `z = -1 / f`
  let ξ : Option σ → K := fun i ↦ i.elim (-(ψ f)⁻¹) fun j ↦ ψ (X j)
  have hξ (p : MvPolynomial σ ℝ) : eval₂ (ψ.comp C) (ξ ∘ some) p = ψ p := by
    change eval₂ (ψ.comp C) (ψ ∘ X) p = ψ p
    rw [← eval₂_comp_left, eval₂_eta]
  obtain ⟨y, hyP, hyQ⟩ := IsRealClosed.exists_eval_of_exists_eval₂ (ψ.comp C)
    (P := {X none}) (Q := {rename some f * X none + 1}) ⟨ξ, fun p hp ↦ by
      rw [Finset.mem_singleton.1 hp, eval₂_X]
      exact neg_nonneg.2 (inv_nonpos.2 hneg.le), fun q hq ↦ by
      rw [Finset.mem_singleton.1 hq, eval₂_add, eval₂_mul, eval₂_rename, hξ, eval₂_X, eval₂_one]
      change ψ f * -(ψ f)⁻¹ + 1 = 0
      rw [mul_neg, mul_inv_cancel₀ hneg.ne, neg_add_cancel]⟩
  have h1 := hyP _ (Finset.mem_singleton_self _)
  have h2 := hyQ _ (Finset.mem_singleton_self _)
  rw [eval_X] at h1
  rw [map_add, map_mul, eval_rename, eval_X, map_one] at h2
  nlinarith [mul_nonneg (hf (y ∘ some)) h1]

end Artin

variable {σ : Type*} [Finite σ]

/-- **Artin's theorem** (Hilbert's 17th problem): a polynomial nonnegative on `ℝⁿ` is a sum of
squares of rational functions: `h² f` is a sum of squares of polynomials for some nonzero `h`.

Known; [Art27], see [Lau09, Corollary 3.14] (as `f = ∑ aⱼ² / bⱼ²`). -/
theorem exists_ne_zero_isSumSq_mul_self_mul {f : MvPolynomial σ ℝ} (hf : ∀ x, 0 ≤ eval x f) :
    ∃ h : MvPolynomial σ ℝ, h ≠ 0 ∧ IsSumSq (h * h * f) := by
  obtain ⟨b, hb, t, ht, e⟩ :=
    Artin.exists_isSumSq_of_isSumSq (D := MvPolynomial σ ℝ) (Artin.isSumSq_algebraMap hf)
  have hbt : t = b * b * f := IsFractionRing.injective (MvPolynomial σ ℝ)
    (FractionRing (MvPolynomial σ ℝ)) (by rw [e, map_mul, map_mul])
  exact ⟨b, hb, hbt ▸ ht⟩

namespace Derives

/-- **Artin's theorem**, as a proof: for a polynomial `f` nonnegative on `ℝⁿ` there are a nonzero
polynomial `h` and a proof of `h² f ≥ 0` from no hypotheses.

Known; [Art27], see [Lau09, Corollary 3.14] (as `f = ∑ aⱼ² / bⱼ²`). -/
theorem artin {f : MvPolynomial σ ℝ} (hf : ∀ x, 0 ≤ eval x f) :
    ∃ h : MvPolynomial σ ℝ, h ≠ 0 ∧ ∃ k Z, Derives (∅ : System σ) k 0 Z (h * h * f) := by
  obtain ⟨h, hh, hs⟩ := exists_ne_zero_isSumSq_mul_self_mul hf
  exact ⟨h, hh, _, _, of_isSumSq ∅ hs le_rfl le_rfl⟩

end Derives

end SoS
