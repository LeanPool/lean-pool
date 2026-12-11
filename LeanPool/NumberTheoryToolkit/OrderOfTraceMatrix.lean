/-
Copyright (c) 2026 Michel Hua, GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua, GrothendieckArchivesProofs contributors
-/
module

public import LeanPool.NumberTheoryToolkit.MinpolyTwoCos
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The order of the matrix `[[α, −1], [1, 0]]`

Adapted and generalized from GrothendieckArchivesProofs.

The matrix `M(α) = [[α, −1], [1, 0]]` has determinant `1` and characteristic polynomial
`X² − α X + 1`. Writing `α = ζ + ζ⁻¹`, its eigenvalues are `ζ` and `ζ⁻¹`, so when `ζ² ≠ 1` the
order of `M(α)` is the order of `ζ`. When `ζ = ±1` the matrix is `±1` times a nontrivial unipotent
matrix, whose order is the characteristic.

Combined with Lehmer's description of the minimal polynomial `Ψₙ` of `2 cos (2π / n)`, this
computes the order of `M(α)` for every root `α` of `Ψₙ` (`n ≥ 3`) in a field `k`: it is `n` in
characteristic `0`. In characteristic `p`, write `n = p ^ r m` with `p ∤ m`. The order is `m` if
`m > 2`. If `m = 1` then `α = 2` and the order is `p`. If `m = 2` then `p` is odd, `α = −2` and
the order is `2 p`.

## Main statements

* `Matrix.orderOf_eq_orderOf_of_add_inv`: for `ζ ≠ 0` with `ζ² ≠ 1`, `M(ζ + ζ⁻¹)` has the order of
  `ζ`.
* `Matrix.orderOf_eq_lcm_of_mul_self_eq_one`: for `s² = 1` in a commutative ring `R`, the order of
  `M(2 s)` is the least common multiple of the characteristic of `R` and the order of `s`.
* `Polynomial.orderOf_of_aeval_minpoly_two_mul_cos`: in characteristic `0`, `M(α)` has order `n`
  for every root `α` of `Ψₙ`.
* `Polynomial.orderOf_of_aeval_minpoly_two_mul_cos_of_two_lt`,
  `Polynomial.orderOf_of_aeval_minpoly_two_mul_cos_prime_pow` and
  `Polynomial.orderOf_of_aeval_minpoly_two_mul_cos_two_mul_prime_pow`: the three cases in
  characteristic `p`.
-/

public section

namespace Matrix

section Field

variable {K : Type*} [Field K]

/-- For `ζ ≠ 0` with `ζ² ≠ 1`, `[[ζ + ζ⁻¹, −1], [1, 0]] ^ N = 1` if and only if `ζ ^ N = 1`:
the matrix is diagonalised by the eigenvectors `(ζ, 1)` and `(ζ⁻¹, 1)`. -/
theorem pow_eq_one_iff_of_add_inv {ζ : K} (hζ : ζ ≠ 0) (h2 : ζ ^ 2 ≠ 1) (N : ℕ) :
    !![ζ + ζ⁻¹, -1; 1, 0] ^ N = 1 ↔ ζ ^ N = 1 := by
  set P : Matrix (Fin 2) (Fin 2) K := !![ζ, ζ⁻¹; 1, 1]
  set D : Matrix (Fin 2) (Fin 2) K := diagonal ![ζ, ζ⁻¹]
  have hPD : SemiconjBy P D !![ζ + ζ⁻¹, -1; 1, 0] := by
    unfold SemiconjBy
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, D] <;> field_simp <;> ring
  have hP : IsUnit P := by
    rw [isUnit_iff_isUnit_det, det_fin_two_of]
    refine isUnit_iff_ne_zero.2 fun h => h2 ?_
    have : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
    have h' : ζ = ζ⁻¹ := by linear_combination h
    rw [sq]; nth_rw 2 [h']; exact this
  have hN := (hPD.pow_right N).eq
  rw [diagonal_pow] at hN
  constructor
  · intro h
    rw [h, one_mul, ← mul_one P, mul_assoc, one_mul] at hN
    have := congrFun₂ (hP.mul_right_inj.1 hN).symm 0 0
    simpa using this.symm
  · intro h
    have hD : diagonal (![ζ, ζ⁻¹] ^ N) = 1 := by
      rw [← diagonal_one]; congr 1; ext i; fin_cases i <;> simp [h, inv_pow]
    rw [hD, mul_one] at hN
    exact hP.mul_left_inj.1 (by rw [one_mul]; exact hN.symm)

/-- For `ζ ≠ 0` with `ζ² ≠ 1`, the matrix `[[ζ + ζ⁻¹, −1], [1, 0]]` has the order of `ζ`. -/
theorem orderOf_eq_orderOf_of_add_inv {ζ : K} (hζ : ζ ≠ 0) (h2 : ζ ^ 2 ≠ 1) :
    orderOf !![ζ + ζ⁻¹, -1; 1, 0] = orderOf ζ :=
  orderOf_eq_orderOf_iff.2 (pow_eq_one_iff_of_add_inv hζ h2)

end Field

section CommRing

variable {R : Type*} [CommRing R] {s : R}

private theorem pow_of_mul_self_eq_one (hs : s * s = 1) (N : ℕ) :
    !![2 * s, -1; 1, 0] ^ N =
      !![s ^ N * (1 + N), -(N * s ^ (N + 1)); N * s ^ (N + 1), s ^ N * (1 - N)] := by
  induction N with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ N ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ]
    · ring
    · linear_combination (-(N + 1) : R) * s ^ N * hs
    · linear_combination ((N : R) - 1) * s ^ N * hs
    · ring

/-- For `s * s = 1`, `[[2 s, −1], [1, 0]] ^ N = 1` if and only if `N = 0` in `R` and
`s ^ N = 1`: the matrix is `s` times a unipotent matrix. -/
theorem pow_eq_one_iff_of_mul_self_eq_one (hs : s * s = 1) (N : ℕ) :
    !![2 * s, -1; 1, 0] ^ N = 1 ↔ (N : R) = 0 ∧ s ^ N = 1 := by
  rw [pow_of_mul_self_eq_one hs]
  have hu : s ^ (N + 1) * s ^ (N + 1) = 1 := by rw [← mul_pow, hs, one_pow]
  constructor
  · intro h
    have h10 := congrFun₂ h 1 0
    have h00 := congrFun₂ h 0 0
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), one_apply_eq] at h10 h00
    have hN : (N : R) = 0 := by linear_combination s ^ (N + 1) * h10 - (N : R) * hu
    rw [hN, add_zero, mul_one] at h00
    exact ⟨hN, h00⟩
  · rintro ⟨hN, h⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN, h]

/-- For `s * s = 1` in a commutative ring `R`, the order of `[[2 s, −1], [1, 0]]` is the least
common multiple of the characteristic of `R` and the order of `s`. -/
theorem orderOf_eq_lcm_of_mul_self_eq_one (hs : s * s = 1) :
    orderOf !![2 * s, -1; 1, 0] = Nat.lcm (ringChar R) (orderOf s) := by
  have key (N : ℕ) : orderOf !![2 * s, -1; 1, 0] ∣ N ↔ Nat.lcm (ringChar R) (orderOf s) ∣ N := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_eq_one_iff_of_mul_self_eq_one hs, Nat.lcm_dvd_iff,
      ringChar.spec, orderOf_dvd_iff_pow_eq_one]
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)

/-- The order of the unipotent matrix `[[2, −1], [1, 0]]` is the characteristic of `R`. -/
theorem orderOf_two_neg_one_one_zero :
    orderOf !![(2 : R), -1; 1, 0] = ringChar R := by
  simpa using orderOf_eq_lcm_of_mul_self_eq_one (R := R) (s := 1) (mul_one 1)

/-- The order of `[[−2, −1], [1, 0]]` is the least common multiple of the characteristic of `R`
and the order of `−1`. -/
theorem orderOf_neg_two_neg_one_one_zero :
    orderOf !![(-2 : R), -1; 1, 0] = Nat.lcm (ringChar R) (orderOf (-1 : R)) := by
  simpa using orderOf_eq_lcm_of_mul_self_eq_one (R := R) (s := -1) (by simp)

end CommRing

end Matrix

namespace Polynomial

open Matrix

variable {k : Type*} [Field k]

/-- The order of `[[α, −1], [1, 0]]` does not change under a field embedding. -/
private theorem orderOf_map_trace_matrix {L : Type*} [Field L] (f : k →+* L) (α : k) :
    orderOf !![f α, -1; 1, 0] = orderOf !![α, -1; 1, 0] := by
  rw [← orderOf_injective f.mapMatrix.toMonoidHom (Matrix.map_injective f.injective)
    !![α, -1; 1, 0]]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A root `α` of `Ψₙ`, `n = p ^ r m`, `p ∤ m`, in an algebraically closed field of characteristic
`p` is `ζ + ζ⁻¹` with `ζ` a primitive `m`-th root of unity. -/
private theorem exists_isPrimitiveRoot_of_aeval_minpoly_two_mul_cos {L : Type*} [Field L]
    [IsAlgClosed L] {p : ℕ} [hp : Fact p.Prime] [CharP L p] {n r m : ℕ} (hn : 3 ≤ n)
    (hnm : n = p ^ r * m) (hpm : ¬p ∣ m) {α : L}
    (hα : aeval α (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))) = 0) :
    ∃ ζ : L, ζ ≠ 0 ∧ α = ζ + ζ⁻¹ ∧ IsPrimitiveRoot ζ m := by
  obtain ⟨ζ, hζ, rfl⟩ := IsAlgClosed.exists_eq_add_inv α
  refine ⟨ζ, hζ, rfl, ?_⟩
  have hroot := isRoot_cyclotomic_of_aeval_minpoly_two_mul_cos hn hζ hα
  have hm : IsRoot (cyclotomic m L) ζ := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rwa [hnm, pow_zero, one_mul] at hroot
    · rw [hnm, cyclotomic_mul_prime_pow_eq L hpm hr, IsRoot, eval_pow] at hroot
      exact (pow_eq_zero_iff'.1 hroot).1
  have : NeZero (m : L) := ⟨fun h => hpm ((CharP.cast_eq_zero_iff L p m).1 h)⟩
  exact isRoot_cyclotomic_iff.1 hm

/-- In characteristic `0`, `[[α, −1], [1, 0]]` has order `n` for every root `α` of the minimal
polynomial of `2 cos (2π / n)`, `n ≥ 3`. -/
theorem orderOf_of_aeval_minpoly_two_mul_cos [CharZero k] {n : ℕ} (hn : 3 ≤ n) {α : k}
    (hα : aeval α (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))) = 0) :
    orderOf !![α, -1; 1, 0] = n := by
  set f := algebraMap k (AlgebraicClosure k)
  have : CharZero (AlgebraicClosure k) := charZero_of_injective_algebraMap f.injective
  rw [← orderOf_map_trace_matrix f]
  have hα' : aeval (f α) (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))) = 0 := by
    rw [aeval_algebraMap_apply, hα, map_zero]
  obtain ⟨ζ, hζ, hfα⟩ := IsAlgClosed.exists_eq_add_inv (f α)
  rw [hfα] at hα' ⊢
  have : NeZero (n : AlgebraicClosure k) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  have hprim := isRoot_cyclotomic_iff.1 (isRoot_cyclotomic_of_aeval_minpoly_two_mul_cos hn hζ hα')
  rw [orderOf_eq_orderOf_of_add_inv hζ fun h => by
    have := Nat.le_of_dvd two_pos (hprim.dvd_of_pow_eq_one 2 h); omega, ← hprim.eq_orderOf]

section CharP

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p]

/-- In characteristic `p`, with `n = p ^ r m`, `p ∤ m` and `m > 2`, `[[α, −1], [1, 0]]` has order
`m` for every root `α` of the minimal polynomial of `2 cos (2π / n)`. -/
theorem orderOf_of_aeval_minpoly_two_mul_cos_of_two_lt {n r m : ℕ} (hn : 3 ≤ n)
    (hnm : n = p ^ r * m) (hpm : ¬p ∣ m) (hm : 2 < m) {α : k}
    (hα : aeval α (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))) = 0) :
    orderOf !![α, -1; 1, 0] = m := by
  set f := algebraMap k (AlgebraicClosure k)
  have : CharP (AlgebraicClosure k) p := charP_of_injective_algebraMap f.injective p
  rw [← orderOf_map_trace_matrix f]
  obtain ⟨ζ, hζ, hfα, hprim⟩ := exists_isPrimitiveRoot_of_aeval_minpoly_two_mul_cos hn hnm hpm
    (α := f α) (by rw [aeval_algebraMap_apply, hα, map_zero])
  rw [hfα, orderOf_eq_orderOf_of_add_inv hζ fun h => by
    have := Nat.le_of_dvd two_pos (hprim.dvd_of_pow_eq_one 2 h); omega, ← hprim.eq_orderOf]

/-- In characteristic `p`, with `n = p ^ r`, every root `α` of the minimal polynomial of
`2 cos (2π / n)` is `2`, and `[[α, −1], [1, 0]]` has order `p`. -/
theorem orderOf_of_aeval_minpoly_two_mul_cos_prime_pow {n r : ℕ} (hn : 3 ≤ n) (hnr : n = p ^ r)
    {α : k} (hα : aeval α (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))) = 0) :
    α = 2 ∧ orderOf !![α, -1; 1, 0] = p := by
  set f := algebraMap k (AlgebraicClosure k)
  have : CharP (AlgebraicClosure k) p := charP_of_injective_algebraMap f.injective p
  obtain ⟨ζ, -, hfα, hprim⟩ := exists_isPrimitiveRoot_of_aeval_minpoly_two_mul_cos (m := 1) hn
    (by rw [hnr, mul_one]) hp.out.not_dvd_one (α := f α)
    (by rw [aeval_algebraMap_apply, hα, map_zero])
  rw [IsPrimitiveRoot.one_right_iff.1 hprim, inv_one, one_add_one_eq_two] at hfα
  have h2 : α = 2 := f.injective (by rw [hfα, map_ofNat])
  subst h2
  exact ⟨rfl, by rw [orderOf_two_neg_one_one_zero, ringChar.eq k p]⟩

/-- In characteristic `p`, with `n = 2 p ^ r`, `p` is odd, every root `α` of the minimal polynomial
of `2 cos (2π / n)` is `−2`, and `[[α, −1], [1, 0]]` has order `2 p`. -/
theorem orderOf_of_aeval_minpoly_two_mul_cos_two_mul_prime_pow {n r : ℕ} (hn : 3 ≤ n)
    (hp2 : p ≠ 2) (hnr : n = 2 * p ^ r) {α : k}
    (hα : aeval α (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))) = 0) :
    α = -2 ∧ orderOf !![α, -1; 1, 0] = 2 * p := by
  set f := algebraMap k (AlgebraicClosure k)
  have : CharP (AlgebraicClosure k) p := charP_of_injective_algebraMap f.injective p
  have hp2' : ¬p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)
  obtain ⟨ζ, -, hfα, hprim⟩ := exists_isPrimitiveRoot_of_aeval_minpoly_two_mul_cos (m := 2) hn
    (by rw [hnr, mul_comm]) hp2' (α := f α) (by rw [aeval_algebraMap_apply, hα, map_zero])
  rw [hprim.eq_neg_one_of_two_right, inv_neg, inv_one, show (-1 : AlgebraicClosure k) + -1 = -2 by
    ring] at hfα
  have h2 : α = -2 := f.injective (by rw [hfα, map_neg, map_ofNat])
  subst h2
  refine ⟨rfl, ?_⟩
  simp only [orderOf_neg_two_neg_one_one_zero, orderOf_neg_one, ringChar.eq k p, hp2,
    ↓reduceIte]
  exact (Nat.Coprime.lcm_eq_mul ((Nat.coprime_primes hp.out Nat.prime_two).2 hp2)).trans
    (mul_comm _ _)

end CharP

end Polynomial
