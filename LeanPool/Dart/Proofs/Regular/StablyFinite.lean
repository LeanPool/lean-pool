/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.ChainConditions.GoldieDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.PowerSeries.Basic

/-! # Finite uniform dimension ⟹ stably finite

This file proves the module-theoretic core of DART's `LOG_000113`
("finite uniform dimension on the left or right ⟹ stably finite"):

* `isDedekindFiniteMonoid_moduleEnd` — **a module of finite uniform (Goldie) dimension has a
  Dedekind-finite endomorphism ring**.  If `f ∘ g = id` but `g ∘ f ≠ id`, then `ker f ≠ 0` and the
  submodules `gᵏ (ker f)` (`k : ℕ`) form an infinite independent family of nonzero submodules.
  (Lam, *Lectures on Modules and Rings*, (6.35): "a module of finite uniform dimension is
  Dedekind finite"; Goodearl–Warfield, *An Introduction to Noncommutative Noetherian Rings*,
  Ch. 5.)
* `isStablyFiniteRing_of_hasFiniteUniformDimension` — the ring-level corollary, obtained from
  `GoldieDimension.lean`'s additivity `hasFiniteUniformDimension_pi_fin` (`Rⁿ` again has finite
  uniform dimension) plus Mathlib's
  `isStablyFiniteRing_iff_isDedekindFiniteMonoid_moduleEnd` (`Mₙ(R)` is Dedekind finite for all
  `n` iff `End_R(Rⁿ)` is).

Neither statement exists in Mathlib: Mathlib's `IsStablyFiniteRing` instances come from
`OrzechProperty`, commutativity, finiteness or finite-dimensionality, none of which covers a
ring of finite uniform dimension (e.g. a left Noetherian noncommutative ring).
-/

@[expose] public section

namespace DartLean

namespace StablyFinite



section ModuleEnd

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- If `f * g = 1` in `Module.End R M` then `fᵏ * gᵏ = 1` for every `k`. -/
theorem pow_mul_pow_eq_one_of_mul_eq_one {f g : Module.End R M} (hfg : f * g = 1) (k : ℕ) :
    f ^ k * g ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ' g, mul_assoc, ← mul_assoc f, hfg, one_mul, ih]

/-- The mixed form: `f^(a+b) * g^b = f^a`. -/
theorem pow_add_mul_pow_eq_pow_of_mul_eq_one {f g : Module.End R M} (hfg : f * g = 1) (a b : ℕ) :
    f ^ (a + b) * g ^ b = f ^ a := by
  rw [pow_add, mul_assoc, pow_mul_pow_eq_one_of_mul_eq_one hfg b, mul_one]

/-- **A module of finite uniform (Goldie) dimension has a Dedekind-finite endomorphism ring.**

Suppose `f * g = 1` in `Module.End R M`, i.e. `f ∘ g = id`, but `g * f ≠ 1`.  Then `f` is not
injective (if it were, `f ∘ (g ∘ f) = f` would force `g ∘ f = id`), so `K := ker f ≠ 0`.  The
family `Nₖ := gᵏ(K)` consists of nonzero submodules (`gᵏ` is injective because `fᵏ gᵏ = 1`), and
it is independent: `fᵏ` kills `N₀ ⊔ ⋯ ⊔ Nₖ₋₁` (since `f^(a+j) g^j = f^a` and `f (K) = 0`) while
`fᵏ` is injective on `Nₖ` (`fᵏ gᵏ = 1`).  That contradicts finite uniform dimension.

Reference: Lam, *Lectures on Modules and Rings*, §6C (6.35). -/
theorem isDedekindFiniteMonoid_moduleEnd (h : HasFiniteUniformDimension R M) :
    IsDedekindFiniteMonoid (Module.End R M) := by
  refine ⟨fun {f g} hfg => ?_⟩
  by_contra hgf
  -- `f * g = 1` makes `f (g (f x)) = f x`, so if `f` were injective we would get `g * f = 1`.
  have happ : ∀ (u v : Module.End R M) (x : M), (u * v) x = u (v x) := fun _ _ _ => rfl
  have hK : LinearMap.ker f ≠ ⊥ := by
    intro hk
    refine hgf (LinearMap.ext fun x => ?_)
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hk
    refine hinj ?_
    have := congrArg (fun t : Module.End R M => t (f x)) hfg
    simpa [happ] using this
  -- `gᵏ` is injective.
  have hginj : ∀ k : ℕ, Function.Injective ((g : Module.End R M) ^ k) := by
    intro k x y hxy
    have hx : (f ^ k * g ^ k) x = (f ^ k * g ^ k) y := by
      simp only [happ]; exact congrArg _ hxy
    rwa [pow_mul_pow_eq_one_of_mul_eq_one hfg k, one_apply_eq_self,
      one_apply_eq_self] at hx
  set N : ℕ → Submodule R M := fun k => (LinearMap.ker f).map ((g : Module.End R M) ^ k) with hN
  have hne : ∀ k, N k ≠ ⊥ := fun k => (map_ne_bot_iff (hginj k)).mpr hK
  -- `fᵏ` annihilates `N j` for `j < k`.
  have hkill : ∀ {j k : ℕ}, j < k → N j ≤ LinearMap.ker ((f : Module.End R M) ^ k) := by
    rintro j k hjk _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, k = (a + 1) + j := ⟨k - j - 1, by omega⟩
    have : ((f : Module.End R M) ^ ((a + 1) + j)) (((g : Module.End R M) ^ j) y) =
        ((f : Module.End R M) ^ (a + 1)) y := by
      rw [← happ, pow_add_mul_pow_eq_pow_of_mul_eq_one hfg]
    simp only [LinearMap.mem_ker, this, pow_succ, happ]
    rw [LinearMap.mem_ker.mp hy, map_zero]
  -- but `fᵏ` is injective on `N k`.
  have hdisj : ∀ k, Disjoint (N k) ((Finset.range k).sup N) := by
    intro k
    rw [disjoint_iff_inf_le]
    rintro x ⟨⟨y, hy, rfl⟩, hxs⟩
    have hzero : ((f : Module.End R M) ^ k) (((g : Module.End R M) ^ k) y) = 0 :=
      LinearMap.mem_ker.mp
        (Finset.sup_le (fun j hj => hkill (Finset.mem_range.mp hj)) hxs)
    rw [← happ, pow_mul_pow_eq_one_of_mul_eq_one hfg k, one_apply_eq_self] at hzero
    simp [hzero]
  exact h ⟨N, hne, iSupIndep_nat_of_disjoint_sup_range N hdisj⟩

end ModuleEnd

section Ring

variable {R : Type*} [Ring R]

/-- **A ring of finite left uniform dimension is stably finite.**

`Rⁿ` again has finite uniform dimension (`hasFiniteUniformDimension_pi_fin`, i.e. additivity of
uniform dimension over finite direct sums), hence `End_R(Rⁿ)` is Dedekind finite
(`isDedekindFiniteMonoid_moduleEnd`), which is exactly Dedekind-finiteness of `Mₙ(R)` by
Mathlib's `isStablyFiniteRing_iff_isDedekindFiniteMonoid_moduleEnd`. -/
theorem isStablyFiniteRing_of_hasFiniteUniformDimension
    (h : HasFiniteUniformDimension R R) : IsStablyFiniteRing R := by
  rw [isStablyFiniteRing_iff_isDedekindFiniteMonoid_moduleEnd]
  exact fun n => isDedekindFiniteMonoid_moduleEnd (hasFiniteUniformDimension_pi_fin h n)

end Ring

end StablyFinite

/-! # Stable finiteness of power series rings (Montgomery's theorem)

This section proves DART's `MP14_P42` (`PROP_000042`, stably finite, is preserved by forming
power series rings): if `R` is stably finite then so is `R⟦X⟧`. This is a classical theorem of
Susan Montgomery (*Von Neumann finiteness of tensor products of algebras*, Comm. Algebra 11
(1983), 595–610, Thm 0.4, stated there for skew power series rings, of which plain `R⟦X⟧` is the
untwisted case), with no analogue in Mathlib (`grep`ping `IsStablyFiniteRing`/`InvariantBasisNumber`
against `Mathlib/RingTheory/PowerSeries` and `Mathlib/RingTheory/Polynomial` turns up nothing).

We follow the elementary "alternative proof" given in Chen–Xu–... [placeholder], reproduced
concretely at arXiv:2505.21030 (*The rank condition and strong rank conditions for Ore
extensions*), built from a single lemma ("Proposition 0.5" there): **the only idempotent power
series with constant term `1` is `1` itself** (`PowerSeries.eq_one_of_isIdempotentElem_of_
constantCoeff_eq_one` below) — a bare computation with the coefficient-convolution formula for
`e * e = e`, needing no hypothesis on `S` beyond being a ring (not even commutativity).
Direct finiteness of `S` then lifts to `S⟦X⟧` (`PowerSeries.isDedekindFiniteMonoid`): `p * q = 1`
forces `constantCoeff p * constantCoeff q = 1` in `S`, hence (by `S` Dedekind finite)
`constantCoeff q * constantCoeff p = 1`, i.e. `q * p` is an idempotent with constant term `1`,
hence `q * p = 1` by the lemma above.

Stable finiteness of `R⟦X⟧` (matrices, not just elements) then needs one more ingredient: a ring
isomorphism `Matrix I I R⟦X⟧ ≃+* (Matrix I I R)⟦X⟧` (`matrixPowerSeriesRingEquiv`, again missing
from Mathlib), transporting `IsDedekindFiniteMonoid (Matrix I I R)⟦X⟧` (an instance of the
element-level fact above, applied to `S := Matrix I I R`) back to `Matrix I I R⟦X⟧`. -/

section PowerSeriesDedekindFinite

open PowerSeries Finset.Nat in
/-- **The only idempotent power series with constant term `1` is `1` itself.** No commutativity
or Dedekind-finiteness hypothesis on `S` is needed: expanding `coeff (n+1) (e * e) = coeff (n+1) e`
via the convolution formula and peeling the two boundary terms `(0, n+1)`/`(n+1, 0)` of the
antidiagonal (both equal to `coeff (n+1) e` since `coeff 0 e = 1`) gives
`coeff (n+1) e = coeff (n+1) e + coeff (n+1) e`, i.e. `coeff (n+1) e = 0`, once every interior term
vanishes by strong induction on the lower coefficients. This is "Proposition 0.5" in the
arXiv:2505.21030 write-up of Montgomery's theorem (see the section docstring above). -/
theorem PowerSeries.eq_one_of_isIdempotentElem_of_constantCoeff_eq_one {S : Type*} [Ring S]
    {e : PowerSeries S} (he : IsIdempotentElem e) (h0 : PowerSeries.constantCoeff e = 1) :
    e = 1 := by
  have h0' : PowerSeries.coeff 0 e = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h0
  have key : ∀ n, PowerSeries.coeff n e = if n = 0 then 1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simpa using h0'
      | n + 1, ih =>
        set F : ℕ × ℕ → S := fun p => PowerSeries.coeff p.1 e * PowerSeries.coeff p.2 e with hF
        have hee : PowerSeries.coeff (n + 1) (e * e) =
            ∑ p ∈ Finset.antidiagonal (n + 1), F p := PowerSeries.coeff_mul _ e e
        rw [IsIdempotentElem.eq he] at hee
        rw [sum_antidiagonal_succ] at hee
        have hT : ∑ p ∈ Finset.antidiagonal n, F (p.1 + 1, p.2) = F (n + 1, 0) := by
          apply Finset.sum_eq_single (n, 0)
          · rintro p hp hne
            have hp1 : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
            have hp2ne : p.2 ≠ 0 := fun h20 => hne (by ext <;> simp_all)
            have hlt : p.1 + 1 < n + 1 := by omega
            have hpos : p.1 + 1 ≠ 0 := by omega
            have hcoeff : PowerSeries.coeff (p.1 + 1) e = 0 := by
              have := ih (p.1 + 1) hlt
              simpa [hpos] using this
            simp [hF, hcoeff]
          · intro hnotmem
            exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnotmem
        rw [hT] at hee
        have hF0 : F (0, n + 1) = PowerSeries.coeff (n + 1) e := by simp [hF, h0']
        have hFn : F (n + 1, 0) = PowerSeries.coeff (n + 1) e := by simp [hF, h0']
        rw [hF0, hFn] at hee
        have h3 : PowerSeries.coeff (n + 1) e + 0 = PowerSeries.coeff (n + 1) e +
            PowerSeries.coeff (n + 1) e := by rw [add_zero]; exact hee
        simpa using (add_left_cancel h3).symm
  ext n
  rw [key n]
  simp [PowerSeries.coeff_one]

/-- **A ring `S` of direct/stable finite type has a direct-finite power series ring.**
`p * q = 1` in `S⟦X⟧` forces `constantCoeff p * constantCoeff q = 1` in `S` (the constant-term ring
hom), hence (`S` Dedekind finite) `constantCoeff q * constantCoeff p = 1`; that makes `q * p` an
idempotent power series with constant term `1`, forced to be `1` by
`PowerSeries.eq_one_of_isIdempotentElem_of_constantCoeff_eq_one`. -/
theorem PowerSeries.isDedekindFiniteMonoid {S : Type*} [Ring S] [IsDedekindFiniteMonoid S] :
    IsDedekindFiniteMonoid (PowerSeries S) := by
  refine ⟨fun {p q} hpq => ?_⟩
  have hc : PowerSeries.constantCoeff p * PowerSeries.constantCoeff q = 1 := by
    rw [← map_mul, hpq, map_one]
  have hc' : PowerSeries.constantCoeff (q * p) = 1 := by
    rw [map_mul]; exact mul_eq_one_symm hc
  have hidem : IsIdempotentElem (q * p) := by
    change (q * p) * (q * p) = q * p
    rw [mul_assoc, ← mul_assoc p q p, hpq, one_mul]
  exact PowerSeries.eq_one_of_isIdempotentElem_of_constantCoeff_eq_one hidem hc'

end PowerSeriesDedekindFinite

section MatrixPowerSeries

/-- **Matrices of power series are the same data as power series of matrices.** The forward map
sends `M : Matrix I I R⟦X⟧` to the power series whose `n`th coefficient is the matrix of `n`th
coefficients `Matrix.of fun i j => coeff n (M i j)`; the two Cauchy-product structures (matrix
multiplication of power-series-valued entries, vs. power-series multiplication of matrix-valued
coefficients) agree because both reduce to the same double sum
`∑ l, ∑ (a,b) ∈ antidiagonal n, (M i l)_a * (N l j)_b`, in either summation order
(`Finset.sum_comm`). Missing from Mathlib (no file connects `Matrix` and `PowerSeries`). -/
noncomputable def matrixPowerSeriesRingEquiv (I : Type*) [Fintype I] [DecidableEq I]
    (R : Type*) [Semiring R] :
    Matrix I I (PowerSeries R) ≃+* PowerSeries (Matrix I I R) where
  toFun M := PowerSeries.mk fun n => Matrix.of fun i j => PowerSeries.coeff n (M i j)
  invFun P := Matrix.of fun i j => PowerSeries.mk fun n => PowerSeries.coeff n P i j
  left_inv M := by ext i j n; simp
  right_inv P := by ext n i j; simp
  map_mul' M N := by
    ext n i j
    simp only [PowerSeries.coeff_mk, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply,
      PowerSeries.coeff_mul, map_sum]
    rw [Finset.sum_comm]
  map_add' M N := by
    ext n i j
    simp only [PowerSeries.coeff_mk, Matrix.of_apply, Matrix.add_apply, map_add]

/-- **Stable finiteness passes to power series rings.** Applying
`PowerSeries.isDedekindFiniteMonoid` at `S := Matrix (Fin n) (Fin n) R` gives
`IsDedekindFiniteMonoid (Matrix (Fin n) (Fin n) R)⟦X⟧`; transport along
`matrixPowerSeriesRingEquiv` (a `RingEquivClass`, so `MulEquivClass.isDedekindFiniteMonoid_iff`
applies) turns this into `IsDedekindFiniteMonoid (Matrix (Fin n) (Fin n) R⟦X⟧)`, for every `n`. -/
theorem isStablyFiniteRing_powerSeries {R : Type*} [Ring R] [IsStablyFiniteRing R] :
    IsStablyFiniteRing (PowerSeries R) := by
  refine ⟨fun n => ?_⟩
  have : IsDedekindFiniteMonoid (Matrix (Fin n) (Fin n) R) :=
    IsStablyFiniteRing.isDedekindFiniteMonoid n
  have : IsDedekindFiniteMonoid (PowerSeries (Matrix (Fin n) (Fin n) R)) :=
    PowerSeries.isDedekindFiniteMonoid
  exact (MulEquivClass.isDedekindFiniteMonoid_iff
    (matrixPowerSeriesRingEquiv (Fin n) R)).mpr inferInstance

end MatrixPowerSeries

end DartLean
