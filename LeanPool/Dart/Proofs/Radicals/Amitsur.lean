/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import LeanPool.Dart.Proofs.Radicals.MatrixJacobson
public import LeanPool.Dart.Proofs.RingProperties.P73.PolynomialIdeal

import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

/-! # Amitsur's theorem: `J(R[t]) = N[t]` with `N = J(R[t]) ∩ R` nil

S. A. Amitsur, *Radicals of polynomial rings*, Canad. J. Math. **8** (1956) 355–361; Lam,
*A First Course in Noncommutative Rings*, 2nd ed., Theorem 5.10 (parts 5.10A/5.10B/5.10C), whose
proof of the hard half is Passman's write-up of an idea of **G. Bergman** (the Jacobson radical of
a `ℤ`-graded ring is a graded ideal — Lam, *FC*, Exercise 5.8).

`R` is an arbitrary, **not necessarily commutative** ring throughout.

## Main results

* `Amitsur.coeff_mul_X_pow_mem_jacobson` — **Bergman's gradedness** (Lam 5.10B): if
  `f = a₀ + a₁t + ⋯ + aₙtⁿ ∈ rad R[t]` then `aᵢtⁱ ∈ rad R[t]` for every `i`.
* `Amitsur.C_coeff_mem_jacobson` — Lam 5.10C: `C aᵢ ∈ rad R[t]`.
* `Amitsur.isNilpotent_of_C_mem_jacobson` — Lam 5.10A: `N = R ∩ rad R[t]` is nil.
* `Amitsur.coeff_mem_jacobson` — **the exported form**: every coefficient of an element of
  `rad R[t]` lies in `rad R`, i.e. `rad R[t] ⊆ (rad R)[t]`.
* `Amitsur.jacobson_polynomial_eq_bot` / `Amitsur.isNilpotent_jacobson_polynomial` /
  `Amitsur.tNilpotent_polynomial` — the three `MP12` consequences, for `P6` (semiprimitive),
  `P21` (nilpotent radical) and `P97` (left T-nilpotent radical).

**Warning.** Amitsur's theorem says the *coefficients* are nilpotent; it does **not** say the
ideal `N[t]` of `R[t]` is nil. "`I` nil ⟹ `I[t]` nil" was Amitsur's *conjecture*, refuted by
Smoktunowicz (J. Algebra **233** (2000) 427–436). See `not_MP12_P22`
    (`RingProperties/P22/MetaRefutations.lean`).

## How the hard half works

Naive substitutions do not reach gradedness: `t ↦ t + c` is an automorphism only for central `c`,
and the Vandermonde inversion it feeds needs torsion-free coefficients. Bergman's fix is to
substitute `t ↦ ζ t` over the cyclotomic extension

```
R⟨ζ_p⟩ := R[x] / (1 + x + ⋯ + x^{p-1}),   ζ := x mod (…),
```

a **free `R`-module of rank `p - 1` on the central elements `1, ζ, …, ζ^{p-2}`**. For a prime
`p > deg f`, `ζⁿf(t) - f(ζt)` has degree `< n`, so induction applies over the bigger ring and
yields `aᵢ(ζⁿ - ζⁱ)tⁱ ∈ rad R⟨ζ_p⟩[t]`; multiplying by the central `ζ^{p-i}·w`, where
`(ζ^{n-i} - 1)·w = p` (this is Lam's (5.11); `w` exists because `ζ` is a primitive `p`-th root of
unity), gives `p·aᵢtⁱ`. The two change-of-rings facts

* `Amitsur.mem_jacobson_of_polyToCyc_mem` (Lam 5.6: `R[t]` is a left-`R[t]`-module direct summand
  of `R⟨ζ_p⟩[t]`, so `rad R⟨ζ_p⟩[t] ∩ R[t] ⊆ rad R[t]`), and
* `Amitsur.polyToCyc_mem_jacobson` (Lam 5.7: `rad R[t]` extends into `rad R⟨ζ_p⟩[t]`; proved by
  the matrix of right multiplication in the `ζ`-coordinates, using
  `DartLean.ring_jacobson_matrix : J(Mₙ A) = Mₙ(J A)`)

move this back to `p·aᵢtⁱ ∈ rad R[t]`; running the argument for two distinct primes `> deg f` and
applying Bézout clears the `p`.
-/

@[expose] public section

universe u

namespace DartLean.Amitsur

open Polynomial Matrix



/-! ## A free central extension and its Jacobson radical -/

section Ext

variable {A B : Type u} [Ring A] [Ring B] {m : ℕ}

/-- The `A`-linear combination `∑ k, ι (a k) * c k`. -/
def lc (ι : A →+* B) (c : Fin m → B) (a : Fin m → A) : B := ∑ k, ι (a k) * c k

variable {ι : A →+* B} {c : Fin m → B}

theorem lc_add (a b : Fin m → A) : lc ι c (a + b) = lc ι c a + lc ι c b := by
  simp [lc, add_mul, Finset.sum_add_distrib]

theorem lc_sub (a b : Fin m → A) : lc ι c (a - b) = lc ι c a - lc ι c b := by
  simp [lc, sub_mul, Finset.sum_sub_distrib]

theorem lc_zero : lc ι c (0 : Fin m → A) = 0 := by simp [lc]

theorem lc_smul_left (x : A) (a : Fin m → A) :
    ι x * lc ι c a = lc ι c (fun k => x * a k) := by
  simp [lc, Finset.mul_sum, mul_assoc]

theorem lc_sum {κ : Type*} (s : Finset κ) (f : κ → Fin m → A) :
    lc ι c (fun r => ∑ k ∈ s, f k r) = ∑ k ∈ s, lc ι c (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [lc]
  | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      rw [← ih, ← lc_add]
      rfl

theorem lc_single (l : Fin m) (x : A) : lc ι c (Pi.single l x) = ι x * c l := by
  classical
  rw [lc, Finset.sum_eq_single l]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ l) h

theorem lc_injective (hindep : ∀ a : Fin m → A, lc ι c a = 0 → a = 0) :
    Function.Injective (lc ι c) := by
  intro a b hab
  have h : a - b = 0 := hindep _ (by rw [lc_sub, hab, sub_self])
  exact sub_eq_zero.mp h

variable (hcomm : ∀ k, ∀ y : B, Commute (c k) y)
include hcomm

theorem lc_mul_right (a : Fin m → A) (x : A) :
    lc ι c a * ι x = lc ι c (fun k => a k * x) := by
  simp only [lc, Finset.sum_mul, map_mul, mul_assoc]
  exact Finset.sum_congr rfl fun k _ => by rw [(hcomm k (ι x)).eq]

/-- **Lam (5.6), fullness half.** If `A` sits inside `B` as the `c k₀`-coordinate of a free
central decomposition, then a unit of `B` coming from `A` is already a unit of `A`. -/
theorem isUnit_of_isUnit_map (hindep : ∀ a : Fin m → A, lc ι c a = 0 → a = 0)
    {k₀ : Fin m} (hk₀ : c k₀ = 1) (hspan : ∀ y : B, ∃ a, lc ι c a = y)
    {u : A} (hu : IsUnit (ι u)) : IsUnit u := by
  classical
  obtain ⟨v, hv1, hv2⟩ : ∃ v : B, ι u * v = 1 ∧ v * ι u = 1 :=
    ⟨hu.unit.inv, hu.unit.val_inv, hu.unit.inv_val⟩
  obtain ⟨a, ha⟩ := hspan hu.unit.inv
  have hone : lc ι c (Pi.single k₀ (1 : A)) = 1 := by rw [lc_single, hk₀, map_one, mul_one]
  have h1 : (fun k => u * a k) = Pi.single k₀ (1 : A) := by
    refine lc_injective hindep ?_
    rw [← lc_smul_left, ha, hone]
    exact hu.unit.val_inv
  have h2 : (fun k => a k * u) = Pi.single k₀ (1 : A) := by
    refine lc_injective hindep ?_
    rw [← lc_mul_right hcomm, ha, hone]
    exact hu.unit.inv_val
  have e1 := congrFun h1 k₀
  have e2 := congrFun h2 k₀
  simp only [Pi.single_eq_same] at e1 e2
  exact ⟨⟨u, a k₀, e1, e2⟩, rfl⟩

/-- **Lam (5.6).** `ι ⁻¹ (rad B) ⊆ rad A`. -/
theorem mem_jacobson_of_map_mem (hindep : ∀ a : Fin m → A, lc ι c a = 0 → a = 0)
    {k₀ : Fin m} (hk₀ : c k₀ = 1) (hspan : ∀ y : B, ∃ a, lc ι c a = y)
    {x : A} (hx : ι x ∈ Ring.jacobson B) : x ∈ Ring.jacobson A := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  refine isUnit_of_isUnit_map hcomm hindep hk₀ hspan ?_
  rw [map_add, map_one, map_mul]
  exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx (ι y)

/-- The key computation behind Lam (5.7): right multiplication by `1 + lc j` is, in the
`c`-coordinates, multiplication by a matrix congruent to the identity modulo `rad A`. -/
theorem exists_left_inv_of_jacobson (hspan : ∀ y : B, ∃ a, lc ι c a = y)
    {k₀ : Fin m} (hk₀ : c k₀ = 1) (j : Fin m → A) (hj : ∀ k, j k ∈ Ring.jacobson A) :
    ∃ z : B, z * (1 + lc ι c j) = 1 := by
  classical
  choose γ hγ using fun (l k : Fin m) => hspan (c l * c k)
  set M : Matrix (Fin m) (Fin m) A := fun l r => ∑ k, j k * γ l k r with hM
  set D : Matrix (Fin m) (Fin m) A := 1 + M with hD
  have hone_row : ∀ l : Fin m, (1 : Matrix (Fin m) (Fin m) A) l = Pi.single l (1 : A) := by
    intro l
    funext r
    by_cases h : l = r
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Pi.single_eq_of_ne (Ne.symm h)]
  have hrow : ∀ l, c l * (1 + lc ι c j) = lc ι c (D l) := by
    intro l
    have h1 : c l * lc ι c j = lc ι c (M l) := by
      have : c l * lc ι c j = ∑ k, ι (j k) * (c l * c k) := by
        rw [lc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          rw [← mul_assoc, (hcomm l (ι (j k))).eq, mul_assoc]
      rw [this]
      have h2 : ∀ k, ι (j k) * (c l * c k) = lc ι c (fun r => j k * γ l k r) := by
        intro k
        rw [← hγ l k, lc_smul_left]
      simp only [h2]
      rw [← lc_sum]
    rw [mul_add, mul_one, h1, hD]
    have : (1 + M) l = (1 : Matrix (Fin m) (Fin m) A) l + M l := rfl
    rw [this, lc_add, hone_row l, lc_single, map_one, one_mul]
  have hmul : ∀ a : Fin m → A, lc ι c a * (1 + lc ι c j) = lc ι c (a ᵥ* D) := by
    intro a
    have : lc ι c a * (1 + lc ι c j) = ∑ l, ι (a l) * (c l * (1 + lc ι c j)) := by
      rw [lc, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc]
    rw [this]
    simp only [hrow, lc_smul_left]
    rw [← lc_sum]
    rfl
  have hMmem : M ∈ Ring.jacobson (Matrix (Fin m) (Fin m) A) := by
    rw [DartLean.ring_jacobson_matrix, Ideal.mem_matrix]
    intro l r
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hj k)
  have hDunit : IsUnit D := by
    have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hMmem 1
    rwa [one_mul] at this
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin m) (Fin m) A, E * D = 1 :=
    ⟨hDunit.unit.inv, hDunit.unit.inv_val⟩
  refine ⟨lc ι c (Pi.single k₀ (1 : A) ᵥ* E), ?_⟩
  rw [hmul, Matrix.vecMul_vecMul, hE, Matrix.vecMul_one, lc_single, hk₀, map_one, one_mul]

/-- **Lam (5.7).** `ι (rad A) ⊆ rad B` for a free central extension. -/
theorem map_mem_jacobson (hspan : ∀ y : B, ∃ a, lc ι c a = y)
    {k₀ : Fin m} (hk₀ : c k₀ = 1) {x : A} (hx : x ∈ Ring.jacobson A) :
    ι x ∈ Ring.jacobson B := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  obtain ⟨a, rfl⟩ := hspan y
  obtain ⟨z, hz⟩ := exists_left_inv_of_jacobson hcomm hspan hk₀ (fun k => a k * x)
    (fun k => Ideal.mul_mem_left _ _ hx)
  refine ⟨z, ?_⟩
  rw [Ideal.mem_bot, sub_eq_zero, mul_assoc, lc_mul_right hcomm]
  rw [mul_add, mul_one] at hz
  rw [← hz, add_comm]

end Ext

/-! ## The cyclotomic extension `R⟨ζ_p⟩ = R[x] / (1 + x + ⋯ + x^{p-1})` -/

section CycExt

variable (R : Type u) [Ring R]

/-- `cycPoly R p = 1 + X + ⋯ + X ^ (p - 1)`. -/
noncomputable def cycPoly (p : ℕ) : R[X] := ∑ i ∈ Finset.range p, X ^ i

variable {R}

theorem coeff_cycPoly (p j : ℕ) : (cycPoly R p).coeff j = if j < p then 1 else 0 := by
  classical
  rw [cycPoly, Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [coeff_X_pow, Ne.symm hb]
    · intro hj; exact absurd (Finset.mem_range.mpr h) hj
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [coeff_X_pow]
    have hne : j ≠ b := by rintro rfl; exact h (Finset.mem_range.mp hb)
    simp [hne]

theorem X_sub_one_mul_cycPoly (p : ℕ) : (X - 1) * cycPoly R p = X ^ p - 1 := by
  have h : X * cycPoly R p = ∑ i ∈ Finset.range p, X ^ (i + 1) := by
    rw [cycPoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← pow_succ']
  have h2 : (∑ i ∈ Finset.range p, (X : R[X]) ^ (i + 1)) + 1 = cycPoly R p + X ^ p := by
    have e1 : ∑ i ∈ Finset.range (p + 1), (X : R[X]) ^ i
        = (∑ i ∈ Finset.range p, (X : R[X]) ^ (i + 1)) + X ^ 0 := Finset.sum_range_succ' _ p
    have e2 : ∑ i ∈ Finset.range (p + 1), (X : R[X]) ^ i
        = (∑ i ∈ Finset.range p, (X : R[X]) ^ i) + X ^ p := Finset.sum_range_succ _ p
    rw [e2] at e1
    simpa [cycPoly] using e1.symm
  rw [sub_mul, one_mul, h, sub_eq_sub_iff_add_eq_add, h2, add_comm]

theorem monic_cycPoly {p : ℕ} (hp : p ≠ 0) : (cycPoly R p).Monic :=
  Polynomial.monic_geom_sum_X hp

theorem natDegree_cycPoly [Nontrivial R] {p : ℕ} (hp : p ≠ 0) :
    (cycPoly R p).natDegree = p - 1 := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  · simp [coeff_cycPoly, show ¬ (j < p) by omega]
  · simp [coeff_cycPoly, show p - 1 < p by omega]

theorem cycPoly_commute (p : ℕ) (g : R[X]) : Commute (cycPoly R p) g := by
  rw [cycPoly]
  refine Commute.sum_left _ _ _ fun i _ => Commute.pow_left ?_ i
  exact Polynomial.X_mul

/-- The two-sided ideal `(1 + x + ⋯ + x^{p-1})` of `R[x]`. -/
noncomputable def cycIdeal (R : Type u) [Ring R] (p : ℕ) : Ideal R[X] :=
  Ideal.span {cycPoly R p}

theorem mem_cycIdeal {p : ℕ} {g : R[X]} : g ∈ cycIdeal R p ↔ ∃ h, h * cycPoly R p = g := by
  rw [cycIdeal, Submodule.mem_span_singleton]
  exact ⟨fun ⟨h, hh⟩ => ⟨h, by simpa [smul_eq_mul] using hh⟩,
    fun ⟨h, hh⟩ => ⟨h, by simpa [smul_eq_mul] using hh⟩⟩

instance (R : Type u) [Ring R] (p : ℕ) : (cycIdeal R p).IsTwoSided where
  mul_mem_of_left := by
    rintro a b ha
    rw [mem_cycIdeal] at ha ⊢
    obtain ⟨h, rfl⟩ := ha
    exact ⟨h * b, by rw [mul_assoc, ← (cycPoly_commute p b).eq, ← mul_assoc]⟩

/-- `R⟨ζ_p⟩ := R[x] / (1 + x + ⋯ + x^{p-1})`, a free `R`-module of rank `p - 1` with a central
`p`-th root of unity `ζ`. -/
abbrev CycExt (R : Type u) [Ring R] (p : ℕ) : Type u := R[X] ⧸ cycIdeal R p

variable (R) in
/-- The quotient map `R[x] → R⟨ζ_p⟩`. -/
noncomputable def cmk (p : ℕ) : R[X] →+* CycExt R p := Ideal.Quotient.mk _

variable (R) in
/-- `R → R⟨ζ_p⟩`. -/
noncomputable def toCyc (p : ℕ) : R →+* CycExt R p := (cmk R p).comp C

variable (R) in
/-- The image `ζ` of `x` in `R⟨ζ_p⟩`. -/
noncomputable def zeta (p : ℕ) : CycExt R p := cmk R p X

theorem cmk_surjective (p : ℕ) : Function.Surjective (cmk R p) :=
  Ideal.Quotient.mk_surjective

theorem zeta_commute (p : ℕ) (y : CycExt R p) : Commute (zeta R p) y := by
  obtain ⟨g, rfl⟩ := cmk_surjective p y
  rw [Commute, SemiconjBy, zeta, ← map_mul, ← map_mul, Polynomial.X_mul]

theorem zeta_pow_commute (p k : ℕ) (y : CycExt R p) : Commute ((zeta R p) ^ k) y :=
  (zeta_commute p y).pow_left k

theorem zeta_pow_card (p : ℕ) : (zeta R p) ^ p = 1 := by
  have h : (X : R[X]) ^ p - 1 ∈ cycIdeal R p :=
    mem_cycIdeal.mpr ⟨X - 1, X_sub_one_mul_cycPoly p⟩
  have := (Ideal.Quotient.eq_zero_iff_mem (I := cycIdeal R p)).mpr h
  rw [map_sub, map_one, map_pow, sub_eq_zero] at this
  exact this

theorem sum_zeta_pow (p : ℕ) : ∑ i ∈ Finset.range p, (zeta R p) ^ i = 0 := by
  have : ∑ i ∈ Finset.range p, (zeta R p) ^ i = cmk R p (cycPoly R p) := by
    rw [cycPoly, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_pow]; rfl
  rw [this]
  exact (Ideal.Quotient.eq_zero_iff_mem (I := cycIdeal R p)).mpr
    (mem_cycIdeal.mpr ⟨1, one_mul _⟩)

end CycExt

/-! ### `R⟨ζ_p⟩` is `R`-free on `1, ζ, …, ζ^{p-2}` -/

section CycBasis

variable {R : Type u} [Ring R] {p : ℕ}

/-- The candidate `R`-basis `1, ζ, …, ζ^{p-2}` of `R⟨ζ_p⟩`. -/
noncomputable def cbasis (R : Type u) [Ring R] (p : ℕ) : Fin (p - 1) → CycExt R p :=
  fun k => (zeta R p) ^ (k : ℕ)

theorem coeff_finSum {m : ℕ} (a : Fin m → R) (j : ℕ) :
    (∑ k : Fin m, C (a k) * X ^ (k : ℕ)).coeff j = if h : j < m then a ⟨j, h⟩ else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j, h⟩ : Fin m)]
    · simp
    · intro b _ hb
      have hne : j ≠ (b : ℕ) := by
        intro hj
        exact hb (Fin.val_inj.mp (by simpa using hj.symm))
      simp [coeff_C_mul, coeff_X_pow, hne]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · refine Finset.sum_eq_zero fun b _ => ?_
    have : j ≠ (b : ℕ) := fun hj => h (hj ▸ b.isLt)
    simp [coeff_C_mul, coeff_X_pow, this]

theorem lc_cbasis (a : Fin (p - 1) → R) :
    lc (toCyc R p) (cbasis R p) a = cmk R p (∑ k : Fin (p - 1), C (a k) * X ^ (k : ℕ)) := by
  rw [lc, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow]
  rfl

theorem cbasis_commute (k : Fin (p - 1)) (y : CycExt R p) : Commute (cbasis R p k) y :=
  zeta_pow_commute p _ y

theorem cbasis_zero (hp : 2 ≤ p) : cbasis R p ⟨0, by omega⟩ = 1 := by
  simp [cbasis]

variable [Nontrivial R]

theorem degree_cycPoly (hp : p ≠ 0) : (cycPoly R p).degree = ((p - 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_cycPoly hp).ne_zero, natDegree_cycPoly hp]

theorem cbasis_span (hp : 2 ≤ p) (y : CycExt R p) :
    ∃ a, lc (toCyc R p) (cbasis R p) a = y := by
  obtain ⟨g, rfl⟩ := cmk_surjective p y
  have hmon : (cycPoly R p).Monic := monic_cycPoly (by omega)
  have hlt : (g %ₘ cycPoly R p).degree < (cycPoly R p).degree :=
    Polynomial.degree_modByMonic_lt g hmon
  have hnd : (g %ₘ cycPoly R p).natDegree < p - 1 := by
    by_cases h0 : g %ₘ cycPoly R p = 0
    · rw [h0]; simp; omega
    · rw [Polynomial.degree_eq_natDegree h0, degree_cycPoly (R := R) (by omega)] at hlt
      exact_mod_cast hlt
  refine ⟨fun k => (g %ₘ cycPoly R p).coeff (k : ℕ), ?_⟩
  rw [lc_cbasis]
  have hsum : (∑ k : Fin (p - 1), C ((g %ₘ cycPoly R p).coeff (k : ℕ)) * X ^ (k : ℕ))
      = g %ₘ cycPoly R p := by
    rw [Fin.sum_univ_eq_sum_range (fun i => C ((g %ₘ cycPoly R p).coeff i) * X ^ i) (p - 1)]
    exact (Polynomial.as_sum_range_C_mul_X_pow' _ hnd).symm
  rw [hsum]
  refine (Ideal.Quotient.eq (I := cycIdeal R p)).mpr (mem_cycIdeal.mpr ⟨-(g /ₘ cycPoly R p), ?_⟩)
  have hkey := Polynomial.modByMonic_add_div g (cycPoly R p)
  calc -(g /ₘ cycPoly R p) * cycPoly R p = -(cycPoly R p * (g /ₘ cycPoly R p)) := by
        rw [neg_mul, (cycPoly_commute p (g /ₘ cycPoly R p)).eq]
    _ = g %ₘ cycPoly R p - g := by
        have hres : g %ₘ cycPoly R p - g = -(cycPoly R p * (g /ₘ cycPoly R p)) := by
          rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, hkey, sub_self]
        exact hres.symm

theorem cbasis_indep (hp : 2 ≤ p) (a : Fin (p - 1) → R)
    (ha : lc (toCyc R p) (cbasis R p) a = 0) : a = 0 := by
  set Φ := cycPoly R p with hΦ
  have hmon : Φ.Monic := monic_cycPoly (by omega)
  set P : R[X] := ∑ k : Fin (p - 1), C (a k) * X ^ (k : ℕ) with hP
  have hmem : P ∈ cycIdeal R p := by
    rw [lc_cbasis] at ha
    exact (Ideal.Quotient.eq_zero_iff_mem (I := cycIdeal R p)).mp ha
  obtain ⟨h, hh⟩ := mem_cycIdeal.mp hmem
  have hdegP : P.degree < Φ.degree := by
    rw [degree_cycPoly (R := R) (by omega)]
    refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun j hj => ?_
    rw [hP, coeff_finSum]
    have hle : p - 1 ≤ j := by exact_mod_cast hj
    have hlt' : ¬ j < p - 1 := Nat.not_lt.mpr hle
    simp [hlt']
  have hh0 : h = 0 := by
    by_contra h0
    rw [← hh, hmon.degree_mul, Polynomial.degree_eq_natDegree h0,
      degree_cycPoly (R := R) (by omega)] at hdegP
    have : (h.natDegree + (p - 1) : ℕ) < ((p - 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast hdegP
    have : h.natDegree + (p - 1) < p - 1 := by exact_mod_cast this
    omega
  have hP0 : P = 0 := by rw [← hh, hh0, zero_mul]
  funext k
  have := congrArg (fun q : R[X] => q.coeff (k : ℕ)) hP0
  rw [hP, coeff_finSum] at this
  simpa [k.isLt] using this

end CycBasis

/-! ### A root of unity `ζ` with `1 + ζ + ⋯ + ζ^{p-1} = 0` divides `p` -/

section RootOfUnity

variable {A : Type*} [Ring A]

theorem pow_eq_pow_mod {ζ : A} {p : ℕ} (hζ : ζ ^ p = 1) (a : ℕ) : ζ ^ a = ζ ^ (a % p) := by
  conv_lhs => rw [← Nat.div_add_mod a p]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

/-- If `ζ` is a `p`-th root of unity with vanishing "cyclotomic sum", then `ζ^j - 1` left-divides
`p` for every `0 < j < p` (`p` prime).  This is Lam's (5.11). -/
theorem exists_mul_eq_natCast {ζ : A} {p j : ℕ} (hpp : p.Prime) (hζ : ζ ^ p = 1)
    (hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0) (hc : ∀ y : A, Commute ζ y)
    (hj0 : 0 < j) (hjp : j < p) :
    ∃ w : A, (∀ y : A, Commute w y) ∧ (ζ ^ j - 1) * w = (p : A) := by
  -- Step 1: `ζ - 1` left-divides `p`.
  have hstep1 : (ζ - 1) * (-(∑ i ∈ Finset.range p, ∑ l ∈ Finset.range i, ζ ^ l)) = (p : A) := by
    rw [mul_neg, Finset.mul_sum]
    have : ∀ i ∈ Finset.range p, (ζ - 1) * (∑ l ∈ Finset.range i, ζ ^ l) = ζ ^ i - 1 :=
      fun i _ => mul_geom_sum ζ i
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, hsum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    simp
  -- Step 2: `ζ^j - 1` left-divides `ζ - 1`, because `ζ = (ζ^j)^k` for `jk ≡ 1 (mod p)`.
  have hp2 : 2 ≤ p := hpp.two_le
  have hcop : Nat.Coprime j p := ((Nat.Prime.coprime_iff_not_dvd hpp).mpr
    (fun hd => by have := Nat.le_of_dvd hj0 hd; omega)).symm
  set k := ((j : ZMod p)⁻¹).val with hk
  have hjk : (j * k) % p = 1 := by
    have h1 : ((j * k : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      rw [hk]
      exact_mod_cast ZMod.mul_val_inv hcop
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
    have hone : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hone] at h2
    exact h2
  have hstep2 : (ζ ^ j - 1) * (∑ l ∈ Finset.range k, (ζ ^ j) ^ l) = ζ - 1 := by
    rw [mul_geom_sum, ← pow_mul, pow_eq_pow_mod hζ, hjk, pow_one]
  have hcpow : ∀ (m : ℕ) (y : A), Commute (ζ ^ m) y := fun m y => (hc y).pow_left m
  have hU : ∀ y : A, Commute (∑ l ∈ Finset.range k, (ζ ^ j) ^ l) y :=
    fun y => Commute.sum_left _ _ _ fun l _ => by
      rw [← pow_mul]; exact hcpow _ y
  have hS : ∀ y : A, Commute (-(∑ i ∈ Finset.range p, ∑ l ∈ Finset.range i, ζ ^ l)) y :=
    fun y => (Commute.sum_left _ _ _ fun i _ =>
      Commute.sum_left _ _ _ fun l _ => hcpow l y).neg_left
  refine ⟨(∑ l ∈ Finset.range k, (ζ ^ j) ^ l) *
    (-(∑ i ∈ Finset.range p, ∑ l ∈ Finset.range i, ζ ^ l)),
    fun y => (hU y).mul_left (hS y), ?_⟩
  rw [← mul_assoc, hstep2, hstep1]

end RootOfUnity

/-! ### The extension `R[t] ⊆ R⟨ζ_p⟩[t]` -/

section PolyExt

variable {R : Type u} [Ring R] {p : ℕ}

theorem coeff_rangeSum (g : ℕ → R) (N j : ℕ) :
    (∑ n ∈ Finset.range N, C (g n) * X ^ n).coeff j = if j < N then g j else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [coeff_C_mul, coeff_X_pow, Ne.symm hb]
    · intro hj; exact absurd (Finset.mem_range.mpr h) hj
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hne : j ≠ b := fun hj => h (hj ▸ Finset.mem_range.mp hb)
    simp [coeff_C_mul, coeff_X_pow, hne]

theorem commute_C_of_central {A : Type*} [Ring A] {z : A} (hz : ∀ y : A, Commute z y)
    (g : A[X]) : Commute (C z) g := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
  rw [coeff_C_mul, coeff_mul_C]
  exact (hz (g.coeff n)).eq

variable (R p) in
/-- The coefficient extension `R[t] → R⟨ζ_p⟩[t]`. -/
noncomputable def polyToCyc : R[X] →+* (CycExt R p)[X] := Polynomial.mapRingHom (toCyc R p)

variable (R p) in
/-- The `R[t]`-basis `1, ζ, …, ζ^{p-2}` of `R⟨ζ_p⟩[t]`. -/
noncomputable def polyBasis : Fin (p - 1) → (CycExt R p)[X] := fun k => C (cbasis R p k)

theorem polyBasis_commute (k : Fin (p - 1)) (g : (CycExt R p)[X]) :
    Commute (polyBasis R p k) g :=
  commute_C_of_central (fun y => cbasis_commute k y) g

theorem coeff_lc_polyBasis (a : Fin (p - 1) → R[X]) (n : ℕ) :
    (lc (polyToCyc R p) (polyBasis R p) a).coeff n
      = lc (toCyc R p) (cbasis R p) (fun k => (a k).coeff n) := by
  rw [lc, Polynomial.finsetSum_coeff, lc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [polyBasis, coeff_mul_C, polyToCyc]
  simp [Polynomial.coeff_map]

theorem polyBasis_zero (hp : 2 ≤ p) : polyBasis R p ⟨0, by omega⟩ = 1 := by
  rw [polyBasis, cbasis_zero hp, map_one]

variable [Nontrivial R]

theorem polyBasis_indep (hp : 2 ≤ p) (a : Fin (p - 1) → R[X])
    (ha : lc (polyToCyc R p) (polyBasis R p) a = 0) : a = 0 := by
  funext k
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
  have h := congrArg (fun q : (CycExt R p)[X] => q.coeff n) ha
  simp only [coeff_lc_polyBasis, Polynomial.coeff_zero] at h
  have := cbasis_indep hp _ h
  simpa using congrFun this k

theorem polyBasis_span (hp : 2 ≤ p) (F : (CycExt R p)[X]) :
    ∃ a, lc (polyToCyc R p) (polyBasis R p) a = F := by
  classical
  choose b hb using fun n : ℕ => cbasis_span hp (F.coeff n)
  refine ⟨fun k => ∑ n ∈ Finset.range (F.natDegree + 1), C (b n k) * X ^ n, ?_⟩
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
  rw [coeff_lc_polyBasis]
  simp only [coeff_rangeSum]
  by_cases h : n < F.natDegree + 1
  · simp only [h, ite_true]
    exact hb n
  · simp only [h, ite_false]
    rw [show (fun _ : Fin (p - 1) => (0 : R)) = 0 from rfl, lc_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

theorem nontrivial_cycExt (hp : 2 ≤ p) : Nontrivial (CycExt R p) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 : lc (toCyc R p) (cbasis R p) (Pi.single ⟨0, by omega⟩ (1 : R)) = 1 := by
    rw [lc_single, cbasis_zero hp, map_one, mul_one]
  have := cbasis_indep hp _ (by rw [h1, h])
  have := congrFun this ⟨0, by omega⟩
  simp at this

theorem mem_jacobson_of_polyToCyc_mem (hp : 2 ≤ p) {f : R[X]}
    (h : polyToCyc R p f ∈ Ring.jacobson (CycExt R p)[X]) : f ∈ Ring.jacobson R[X] :=
  mem_jacobson_of_map_mem (fun k y => polyBasis_commute k y) (polyBasis_indep hp)
    (polyBasis_zero hp) (polyBasis_span hp) h

theorem polyToCyc_mem_jacobson (hp : 2 ≤ p) {f : R[X]}
    (h : f ∈ Ring.jacobson R[X]) : polyToCyc R p f ∈ Ring.jacobson (CycExt R p)[X] :=
  map_mem_jacobson (fun k y => polyBasis_commute k y) (polyBasis_span hp) (polyBasis_zero hp) h

end PolyExt

/-! ### The substitution `t ↦ z·t` for a central unit `z` -/

section ScaleX

variable {A : Type u} [Ring A] {z z' : A}

theorem commute_C_mul_X (hz : ∀ y : A, Commute z y) (a : A) :
    Commute (C a) (C z * X) :=
  Commute.mul_right (commute_C_of_central hz (C a)).symm (Polynomial.X_mul).symm

/-- The ring endomorphism of `A[t]` sending `t ↦ z·t`, for `z` central. -/
noncomputable def scaleX (hz : ∀ y : A, Commute z y) : A[X] →+* A[X] :=
  Polynomial.eval₂RingHom' C (C z * X) (commute_C_mul_X hz)

theorem coeff_scaleX (hz : ∀ y : A, Commute z y) (f : A[X]) (n : ℕ) :
    (scaleX hz f).coeff n = f.coeff n * z ^ n := by
  induction f using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add, Polynomial.coeff_add, hg, hh, Polynomial.coeff_add, add_mul]
  | monomial k a =>
      have hmon : (Polynomial.monomial k a : A[X]) = C a * X ^ k := by
        rw [Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, map_mul, map_pow]
      have hCz : ((scaleX hz) (C a) : A[X]) = C a := Polynomial.eval₂_C _ _
      have hCX : ((scaleX hz) X : A[X]) = C z * X := Polynomial.eval₂_X _ _
      rw [hCz, hCX, (commute_C_of_central hz X).mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : n = k
      · subst h; simp
      · simp [h]

theorem scaleX_surjective (hz : ∀ y : A, Commute z y) (hz' : ∀ y : A, Commute z' y)
    (h : z * z' = 1) : Function.Surjective (scaleX hz) := by
  intro g
  refine ⟨scaleX hz' g, ?_⟩
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
  rw [coeff_scaleX, coeff_scaleX, mul_assoc, ← (hz' z).mul_pow, (hz' z).eq, h, one_pow, mul_one]

end ScaleX

/-! ## Amitsur's theorem

Lam, *A First Course in Noncommutative Rings*, 2nd ed., Theorem 5.10 (5.10A/5.10B/5.10C),
after Passman and G. Bergman.  -/

section Main

variable {R : Type u} [Ring R]

/-- **One prime's worth of Lam's (5.10B).**  Working inside `R⟨ζ_P⟩[t]` and comparing `f(t)` with
`f(ζ t)` produces `P · aᵢ tⁱ ∈ rad R[t]` for every `i < n`. -/
theorem natCast_mul_coeff_mem_jacobson [Nontrivial R] {n P : ℕ} (hP : P.Prime) (hnP : n < P)
    (ih : ∀ (S : Type u) [Ring S] (g : S[X]), g.natDegree ≤ n - 1 → g ∈ Ring.jacobson S[X] →
      ∀ j, C (g.coeff j) * X ^ j ∈ Ring.jacobson S[X])
    (f : R[X]) (hdeg : f.natDegree ≤ n) (hf : f ∈ Ring.jacobson R[X]) {i : ℕ} (hi : i < n) :
    C ((P : R) * f.coeff i) * X ^ i ∈ Ring.jacobson R[X] := by
  have hP2 : 2 ≤ P := hP.two_le
  have : Nontrivial (CycExt R P) := nontrivial_cycExt hP2
  have hζc : ∀ y, Commute (zeta R P) y := zeta_commute P
  have hζp : (zeta R P) ^ P = 1 := zeta_pow_card P
  have hpowc : ∀ (m : ℕ) (y : CycExt R P), Commute ((zeta R P) ^ m) y :=
    fun m y => (hζc y).pow_left m
  -- `F = f` viewed in `R⟨ζ_P⟩[t]`.
  have hFJ : polyToCyc R P f ∈ Ring.jacobson (CycExt R P)[X] := polyToCyc_mem_jacobson hP2 hf
  have hFcoeff : ∀ j, (polyToCyc R P f).coeff j = toCyc R P (f.coeff j) := by
    intro j; simp [polyToCyc, Polynomial.coeff_map]
  have hFdeg : (polyToCyc R P f).natDegree ≤ n :=
    le_trans (Polynomial.natDegree_map_le) hdeg
  -- The substitution `t ↦ ζ t` is an automorphism, so it preserves the radical.
  have hinv : (zeta R P) * (zeta R P) ^ (P - 1) = 1 := by
    rw [← pow_succ', show P - 1 + 1 = P from by omega]
    exact hζp
  have : RingHomSurjective (scaleX hζc) :=
    ⟨scaleX_surjective hζc (fun y => hpowc (P - 1) y) hinv⟩
  have hσFJ : scaleX hζc (polyToCyc R P f) ∈ Ring.jacobson (CycExt R P)[X] :=
    Ring.map_jacobson_le (scaleX hζc) ⟨_, hFJ, rfl⟩
  -- `G(t) = ζⁿ f(t) - f(ζ t)` lies in the radical and has degree `< n`.
  set G : (CycExt R P)[X] :=
    C ((zeta R P) ^ n) * polyToCyc R P f - scaleX hζc (polyToCyc R P f) with hGdef
  have hGJ : G ∈ Ring.jacobson (CycExt R P)[X] :=
    Submodule.sub_mem _ (Ideal.mul_mem_left _ _ hFJ) hσFJ
  have hGcoeff : ∀ j, G.coeff j
      = ((zeta R P) ^ n - (zeta R P) ^ j) * toCyc R P (f.coeff j) := by
    intro j
    rw [hGdef, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_scaleX, sub_mul, hFcoeff,
      (hpowc j (toCyc R P (f.coeff j))).eq]
  have hGdeg : G.natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hGcoeff]
    rcases eq_or_lt_of_le (show n ≤ j from by omega) with h | h
    · rw [← h, sub_self, zero_mul]
    · have hz : f.coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg h)
      rw [hz, map_zero, mul_zero]
  -- Induction hypothesis over the bigger ring.
  have hGi := ih (CycExt R P) G hGdeg hGJ i
  -- `(ζⁿ - ζⁱ)` left-divides `P` after multiplying by the central unit `ζ^{P-i}`.
  obtain ⟨w, hwc, hw⟩ := exists_mul_eq_natCast hP hζp (sum_zeta_pow P) hζc
    (show 0 < n - i from by omega) (show n - i < P from by omega)
  set u : CycExt R P := (zeta R P) ^ (P - i) * w with hu
  have huc : ∀ y, Commute u y := fun y => (hpowc (P - i) y).mul_left (hwc y)
  have hkey : ((zeta R P) ^ n - (zeta R P) ^ i) * u = (P : CycExt R P) := by
    rw [hu, ← mul_assoc, sub_mul, ← pow_add, ← pow_add,
      show n + (P - i) = (n - i) + P from by omega,
      show i + (P - i) = P from by omega, pow_add, hζp, mul_one, hw]
  -- Multiply `C (G.coeff i) * Xⁱ ∈ J₁` on the right by the central `C u`.
  have hmul : C (G.coeff i) * X ^ i * C u
      = polyToCyc R P (C ((P : R) * f.coeff i) * X ^ i) := by
    have hXu : (X : (CycExt R P)[X]) ^ i * C u = C u * X ^ i :=
      ((commute_C_of_central huc X).pow_right i).eq.symm
    rw [mul_assoc, hXu, ← mul_assoc, ← map_mul, hGcoeff, mul_assoc,
      ← (huc (toCyc R P (f.coeff i))).eq, ← mul_assoc, hkey]
    simp [polyToCyc, Polynomial.map_pow]
  have : polyToCyc R P (C ((P : R) * f.coeff i) * X ^ i) ∈ Ring.jacobson (CycExt R P)[X] := by
    rw [← hmul]
    exact Ideal.mul_mem_right _ _ hGi
  exact mem_jacobson_of_polyToCyc_mem hP2 this

/-- Bezout: knowing `P·a·tʲ` and `Q·a·tʲ` are in the radical for coprime `P, Q` gives `a·tʲ`. -/
theorem mem_jacobson_of_coprime {S : Type u} [Ring S] {P Q : ℕ} (hPQ : Nat.Coprime P Q)
    {a : S} {j : ℕ}
    (hp : C ((P : S) * a) * X ^ j ∈ Ring.jacobson S[X])
    (hq : C ((Q : S) * a) * X ^ j ∈ Ring.jacobson S[X]) :
    C a * X ^ j ∈ Ring.jacobson S[X] := by
  obtain ⟨c, d, hcd⟩ := Nat.isCoprime_iff_coprime.mpr hPQ
  have hC : (c • C ((P : S) * a) + d • C ((Q : S) * a) : S[X]) = C a := by
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    congr 1
    have : c • ((P : S) * a) + d • ((Q : S) * a)
        = (((c * (P : ℤ) + d * (Q : ℤ)) : ℤ) : S) * a := by
      simp only [zsmul_eq_mul]
      push_cast
      noncomm_ring
    rw [this, hcd]
    simp
  have hsum : c • (C ((P : S) * a) * X ^ j) + d • (C ((Q : S) * a) * X ^ j)
      = C a * X ^ j := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← add_mul, hC]
  rw [← hsum]
  exact Submodule.add_mem _ (zsmul_mem hp c) (zsmul_mem hq d)

/-- **Lam (5.10B).**  If `f = a₀ + a₁t + ⋯ + aₙtⁿ ∈ rad R[t]`, then `aᵢ tⁱ ∈ rad R[t]` for
every `i`.  (Equivalently: `rad R[t]` is a graded ideal — G. Bergman's theorem for the
`ℕ`-graded ring `R[t]`.)  The induction is over the degree bound and runs over *all* rings at
once, because the inductive step passes to the cyclotomic extension `R⟨ζ_P⟩`. -/
theorem coeff_mul_X_pow_mem_jacobson :
    ∀ n : ℕ, ∀ (S : Type u) [Ring S] (g : S[X]), g.natDegree ≤ n → g ∈ Ring.jacobson S[X] →
      ∀ j, C (g.coeff j) * X ^ j ∈ Ring.jacobson S[X] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S _ g hdeg hg j
    rcases subsingleton_or_nontrivial S with hs | hn
    · have : Subsingleton S[X] := inferInstance
      rw [Subsingleton.elim (C (g.coeff j) * X ^ j) 0]
      exact Submodule.zero_mem _
    · rcases Nat.eq_zero_or_pos n with rfl | hn1
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [pow_zero, mul_one, ← Polynomial.eq_C_of_natDegree_le_zero hdeg]
          exact hg
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
          exact Submodule.zero_mem _
      · -- two distinct primes bigger than `n`
        obtain ⟨P, hPn, hP⟩ := Nat.exists_infinite_primes (n + 1)
        obtain ⟨Q, hQP, hQ⟩ := Nat.exists_infinite_primes (P + 1)
        have hPQne : P ≠ Q := by omega
        have hcop : Nat.Coprime P Q := (Nat.coprime_primes hP hQ).mpr hPQne
        have ihstep : ∀ (T : Type u) [Ring T] (h : T[X]), h.natDegree ≤ n - 1 →
            h ∈ Ring.jacobson T[X] → ∀ l, C (h.coeff l) * X ^ l ∈ Ring.jacobson T[X] :=
          ih (n - 1) (by omega)
        have hlow : ∀ l, l < n → C (g.coeff l) * X ^ l ∈ Ring.jacobson S[X] := by
          intro l hl
          exact mem_jacobson_of_coprime hcop
            (natCast_mul_coeff_mem_jacobson hP (by omega) ihstep g hdeg hg hl)
            (natCast_mul_coeff_mem_jacobson hQ (by omega) ihstep g hdeg hg hl)
        rcases lt_trichotomy j n with hj | rfl | hj
        · exact hlow j hj
        · -- the top coefficient: subtract the lower ones from `g` itself
          have hg' : g = ∑ l ∈ Finset.range (j + 1), C (g.coeff l) * X ^ l :=
            Polynomial.as_sum_range_C_mul_X_pow' g (by omega)
          have h2 : g = (∑ l ∈ Finset.range j, C (g.coeff l) * X ^ l) + C (g.coeff j) * X ^ j := by
            rw [Finset.sum_range_succ (fun l => C (g.coeff l) * X ^ l) j] at hg'
            exact hg'
          rw [eq_sub_of_add_eq' h2.symm]
          exact Submodule.sub_mem _ hg
            (Submodule.sum_mem _ fun l hl => hlow l (Finset.mem_range.mp hl))
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
          exact Submodule.zero_mem _

/-! ### The substitution `t ↦ t + b` -/

section ShiftX

variable {A : Type u} [Ring A] {b : A}

theorem commute_C_X_add_C (hb : ∀ y : A, Commute b y) (a : A) :
    Commute (C a) (X + C b) :=
  Commute.add_right (Polynomial.X_mul).symm (commute_C_of_central hb (C a)).symm

/-- The ring endomorphism of `A[t]` sending `t ↦ t + b`, for `b` central. -/
noncomputable def shiftX (hb : ∀ y : A, Commute b y) : A[X] →+* A[X] :=
  Polynomial.eval₂RingHom' C (X + C b) (commute_C_X_add_C hb)

theorem shiftX_C (hb : ∀ y : A, Commute b y) (a : A) : shiftX hb (C a) = C a :=
  Polynomial.eval₂_C _ _

theorem shiftX_X (hb : ∀ y : A, Commute b y) : shiftX hb (X : A[X]) = X + C b :=
  Polynomial.eval₂_X _ _

theorem shiftX_surjective (hb : ∀ y : A, Commute b y) : Function.Surjective (shiftX hb) := by
  have hb' : ∀ y : A, Commute (-b) y := fun y => (hb y).neg_left
  intro g
  refine ⟨shiftX hb' g, ?_⟩
  induction g using Polynomial.induction_on' with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        shiftX_C, shiftX_X, shiftX_C, map_add, shiftX_X, shiftX_C, map_neg]
      congr 2
      abel

end ShiftX

/-! ### Amitsur's theorem -/

/-- **Lam (5.10C).**  Every coefficient of an element of `rad R[t]` is itself (as a constant
polynomial) in `rad R[t]`. -/
theorem C_coeff_mem_jacobson {S : Type u} [Ring S] {g : S[X]} (hg : g ∈ Ring.jacobson S[X])
    (j : ℕ) : C (g.coeff j) ∈ Ring.jacobson S[X] := by
  have h1 := coeff_mul_X_pow_mem_jacobson g.natDegree S g le_rfl hg j
  have hb : ∀ y : S, Commute (1 : S) y := fun y => Commute.one_left y
  have : RingHomSurjective (shiftX hb) := ⟨shiftX_surjective hb⟩
  have h2 : shiftX hb (C (g.coeff j) * X ^ j) ∈ Ring.jacobson S[X] :=
    Ring.map_jacobson_le (shiftX hb) ⟨_, h1, rfl⟩
  have h3 : shiftX hb (C (g.coeff j) * X ^ j) = C (g.coeff j) * (X + 1) ^ j := by
    rw [map_mul, map_pow, shiftX_C, shiftX_X, map_one]
  rw [h3] at h2
  have h4 := coeff_mul_X_pow_mem_jacobson (C (g.coeff j) * (X + 1) ^ j).natDegree S _ le_rfl h2 0
  have hconst : ∀ k : ℕ, ((X + 1 : S[X]) ^ k).coeff 0 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ, Polynomial.mul_coeff_zero, ihk]; simp
  rw [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, hconst, mul_one, pow_zero,
    mul_one] at h4
  exact h4

section Corollaries

variable {R : Type u} [Ring R]

theorem isUnit_of_isUnit_C {b : R} (h : IsUnit (C b : R[X])) : IsUnit b := by
  obtain ⟨v, hv1, hv2⟩ : ∃ v : R[X], C b * v = 1 ∧ v * C b = 1 :=
    ⟨h.unit.inv, h.unit.val_inv, h.unit.inv_val⟩
  refine ⟨⟨b, v.coeff 0, ?_, ?_⟩, rfl⟩
  · have := congrArg (fun q : R[X] => q.coeff 0) hv1
    simpa [Polynomial.mul_coeff_zero] using this
  · have := congrArg (fun q : R[X] => q.coeff 0) hv2
    simpa [Polynomial.mul_coeff_zero] using this

/-- **Lam (5.10A).**  `N = R ∩ rad R[t]` is a nil ideal: invert `1 - a·t`. -/
theorem isNilpotent_of_C_mem_jacobson {a : R} (h : C a ∈ Ring.jacobson R[X]) :
    IsNilpotent a := by
  obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h (-X)
  have hne : (1 : R[X]) + -X * C a = 1 - C a * X := by
    rw [neg_mul, ← sub_eq_add_neg, Polynomial.X_mul]
  rw [hne] at hu
  obtain ⟨g, hg⟩ : ∃ g : R[X], (1 - C a * X) * g = 1 :=
    ⟨↑u⁻¹, by rw [← hu]; exact u.mul_inv⟩
  have hexp : ∀ k : ℕ, g.coeff k = a ^ k := by
    intro k
    induction k with
    | zero =>
        have := congrArg (fun q : R[X] => q.coeff 0) hg
        simp only [sub_mul, one_mul, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero] at this
        rw [mul_assoc, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
          Polynomial.coeff_X_zero, zero_mul, mul_zero, sub_zero] at this
        simpa using this
    | succ k ihk =>
        have := congrArg (fun q : R[X] => q.coeff (k + 1)) hg
        simp only [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_one] at this
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] at this
        simp only [Nat.succ_ne_zero, ite_false] at this
        have h2 : g.coeff (k + 1) - a * g.coeff k = 0 := by simpa using this
        rw [ihk] at h2
        rw [pow_succ']
        exact sub_eq_zero.mp h2
  refine ⟨g.natDegree + 1, ?_⟩
  rw [← hexp]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- `N = R ∩ rad R[t]` sits inside `rad R`. -/
theorem mem_jacobson_of_C_mem_jacobson {a : R} (h : C a ∈ Ring.jacobson R[X]) :
    a ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  refine isUnit_of_isUnit_C ?_
  rw [map_add, map_one, map_mul]
  exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h (C y)

/-- **Amitsur's theorem (Lam FC 5.10), the exported form.**  Every coefficient of an element of
`rad R[t]` lies in `rad R` (and is in fact nilpotent).  In particular
`rad R[t] ⊆ (rad R)[t]`. -/
theorem coeff_mem_jacobson {f : R[X]} (hf : f ∈ Ring.jacobson R[X]) (i : ℕ) :
    f.coeff i ∈ Ring.jacobson R :=
  mem_jacobson_of_C_mem_jacobson (C_coeff_mem_jacobson hf i)

/-- **Amitsur's theorem, nilpotence half.**  Every coefficient of an element of `rad R[t]` is
nilpotent. -/
theorem isNilpotent_coeff {f : R[X]} (hf : f ∈ Ring.jacobson R[X]) (i : ℕ) :
    IsNilpotent (f.coeff i) :=
  isNilpotent_of_C_mem_jacobson (C_coeff_mem_jacobson hf i)

end Corollaries

end Main

/-! ### Consequences for `MP12` -/

section Consequences

variable {R : Type u} [Ring R]

/-- **`rad R[t] ⊆ (rad R)[t]`** — Amitsur, packaged with `DartLean.polynomialIdeal`. -/
theorem jacobson_polynomial_le :
    Ring.jacobson R[X] ≤ polynomialIdeal (Ring.jacobson R) :=
  fun _ hf n => coeff_mem_jacobson hf n

theorem polynomialIdeal_mul_le (I J : Ideal R) :
    polynomialIdeal I * polynomialIdeal J ≤ polynomialIdeal (I * J) := by
  refine Submodule.mul_le.mpr fun f hf g hg n => ?_
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun ij _ => Submodule.mul_mem_mul (hf ij.1) (hg ij.2)

theorem polynomialIdeal_pow_le (I : Ideal R) (k : ℕ) :
    polynomialIdeal I ^ k ≤ polynomialIdeal (I ^ k) := by
  induction k with
  | zero =>
      rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top]
      exact fun _ _ _ => Submodule.mem_top
  | succ k ihk =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      refine le_trans (Submodule.mul_le.mpr fun a ha b hb =>
        Submodule.mul_mem_mul (ihk ha) hb) (polynomialIdeal_mul_le _ _)

@[simp] theorem polynomialIdeal_bot : polynomialIdeal (⊥ : Ideal R) = ⊥ := by
  refine le_antisymm (fun f hf => ?_) bot_le
  rw [Ideal.mem_bot]
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
  simpa using hf n

/-- **`MP12` for semiprimitivity**: `rad R = 0 ⟹ rad R[t] = 0`. -/
theorem jacobson_polynomial_eq_bot (h : Ring.jacobson R = ⊥) :
    Ring.jacobson R[X] = ⊥ := by
  refine le_antisymm (fun f hf => ?_) bot_le
  rw [Ideal.mem_bot]
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
  have hn := coeff_mem_jacobson hf n
  rw [h, Ideal.mem_bot] at hn
  simpa using hn

/-- **`MP12` for a nilpotent radical**: `rad R` nilpotent `⟹` `rad R[t]` nilpotent, with the
same index. -/
theorem isNilpotent_jacobson_polynomial (h : IsNilpotent (Ring.jacobson R)) :
    IsNilpotent (Ring.jacobson R[X]) := by
  obtain ⟨k, hk⟩ := h
  have key : ∀ m : ℕ, Ring.jacobson R[X] ^ m ≤ polynomialIdeal (Ring.jacobson R ^ m) := by
    intro m
    induction m with
    | zero =>
        rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top]
        exact fun _ _ _ => Submodule.mem_top
    | succ m ihm =>
        rw [Submodule.pow_succ, Submodule.pow_succ]
        refine le_trans (Submodule.mul_le.mpr fun a ha b hb =>
          Submodule.mul_mem_mul (ihm ha) (jacobson_polynomial_le hb)) ?_
        exact polynomialIdeal_mul_le _ _
  refine ⟨k, ?_⟩
  rw [Submodule.zero_eq_bot] at hk ⊢
  refine le_antisymm (le_trans (key k) ?_) bot_le
  rw [hk, polynomialIdeal_bot]

end Consequences

/-! ### Left T-nilpotence passes from `N` to `N[t]` (König's lemma) -/

section PolyTNilpotent

open MatrixTNilpotent

variable {R : Type u} [Ring R]

/-- **From a nonzero product of polynomials to a nonzero product of chosen coefficients.** -/
theorem exists_coeff_path (f : ℕ → R[X]) :
    ∀ (l k : ℕ) (x : R), C x * seqProd f k l ≠ 0 →
      ∃ d : ℕ → ℕ, x * seqProd (fun t => (f t).coeff (d t)) k l ≠ 0 := by
  intro l
  induction l with
  | zero =>
      intro k x hx
      refine ⟨fun _ => 0, ?_⟩
      rw [seqProd_zero, mul_one]
      rw [seqProd_zero, mul_one] at hx
      exact fun h => hx (by rw [h, map_zero])
  | succ l ih =>
      classical
      intro k x hx
      rw [seqProd_succ, ← mul_assoc] at hx
      have hexp : C x * f k
          = ∑ i ∈ Finset.range ((f k).natDegree + 1), C (x * (f k).coeff i) * X ^ i := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (f k)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← map_mul]
      rw [hexp, Finset.sum_mul] at hx
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      have hi' : C (x * (f k).coeff i) * seqProd f (k + 1) l ≠ 0 := by
        intro h0
        refine hi ?_
        have hXQ : (X : R[X]) ^ i * seqProd f (k + 1) l = seqProd f (k + 1) l * X ^ i :=
          (Commute.pow_left (Polynomial.X_mul) i).eq
        rw [mul_assoc, hXQ, ← mul_assoc, h0, zero_mul]
      obtain ⟨d, hd⟩ := ih (k + 1) (x * (f k).coeff i) hi'
      refine ⟨Function.update d k i, ?_⟩
      have hupd : ∀ t, k + 1 ≤ t → Function.update d k i t = d t := fun t ht =>
        Function.update_of_ne (by omega) _ _
      rw [seqProd_succ, Function.update_self, ← mul_assoc,
        seqProd_congr (f := fun t => (f t).coeff (Function.update d k i t))
          (g := fun t => (f t).coeff (d t)) (k + 1) l
          fun t ht _ => by rw [hupd t ht]]
      exact hd

/-- "`x` extends to arbitrarily long nonzero coefficient-products from index `k` on." -/
def PExt (f : ℕ → R[X]) (k : ℕ) (x : R) : Prop :=
  ∀ l : ℕ, ∃ d : ℕ → ℕ, x * seqProd (fun t => (f t).coeff (d t)) k l ≠ 0

/-- **The König step.**  Only finitely many coefficients of `f k` are nonzero, so pigeonhole
picks one that works at every length. -/
theorem exists_pext_succ (f : ℕ → R[X]) (k : ℕ) (x : R) (h : PExt f k x) :
    ∃ i : ℕ, PExt f (k + 1) (x * (f k).coeff i) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin ((f k).natDegree + 1), ∀ l, ∃ d : ℕ → ℕ,
      (x * (f k).coeff (i : ℕ)) * seqProd (fun t => (f t).coeff (d t)) (k + 1) l ≠ 0 := by
    refine exists_forall_of_antitone (fun i l hl => ?_) (fun l => ?_)
    · obtain ⟨d, hd⟩ := hl
      exact ⟨d, mul_seqProd_ne_zero_of_le (Nat.le_succ l) hd⟩
    · obtain ⟨d, hd⟩ := h (l + 1)
      rw [seqProd_succ, ← mul_assoc] at hd
      have hdk : d k ≤ (f k).natDegree := by
        by_contra hc
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_mul] at hd
        exact hd rfl
      exact ⟨⟨d k, by omega⟩, d, hd⟩
  exact ⟨(i : ℕ), hi⟩

/-- **Left T-nilpotence passes from an ideal `I` to `I[t]`.**  This is the second half of
`MP12` for `PROP_000097`: by Amitsur every coefficient of an element of `rad R[t]` lies in
`rad R`, and a sequence in `(rad R)[t]` with no vanishing initial product would, by König's
lemma, produce a sequence of coefficients in `rad R` with no vanishing initial product. -/
theorem tNilpotent_polynomial {I : Ideal R}
    (hT : ∀ g : ℕ → R, (∀ i, g i ∈ I) →
      ∃ N : ℕ, (List.ofFn fun i : Fin (N + 1) => g i).prod = 0)
    (f : ℕ → R[X]) (hf : ∀ i n, (f i).coeff n ∈ I) :
    ∃ N : ℕ, (List.ofFn fun i : Fin (N + 1) => f i).prod = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hpoly : ∀ l : ℕ, seqProd f 0 l ≠ 0 := by
    have h1 : seqProd f 0 1 ≠ 0 := by
      have h := hcon 0
      rwa [← seqProd_eq_listProd_zero]
    intro l
    match l with
    | 0 =>
        have : Nontrivial R[X] := nontrivial_of_ne _ _ h1
        simp
    | (l + 1) =>
        have := hcon l
        rwa [seqProd_eq_listProd_zero] at this
  have hbase : PExt f 0 1 := fun l =>
    exists_coeff_path f l 0 1 (by rw [map_one, one_mul]; exact hpoly l)
  have hstep := exists_pext_succ (R := R) f
  choose nxt hnxt using hstep
  let g : (k : ℕ) → {x : R // PExt f k x} := fun k =>
    Nat.rec (motive := fun k => {x : R // PExt f k x}) ⟨1, hbase⟩
      (fun k q => ⟨q.val * (f k).coeff (nxt k q.val q.property), hnxt k q.val q.property⟩) k
  set acc : ℕ → R := fun k => (g k).val with hacc
  set b : ℕ → R := fun k => (f k).coeff (nxt k (g k).val (g k).property) with hb
  have hrec : ∀ k, acc (k + 1) = acc k * b k := fun _ => rfl
  have haccseq : ∀ k, acc k = seqProd b 0 k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hrec k, ih, seqProd_succ_last, Nat.zero_add]
  have haccne : ∀ k, acc k ≠ 0 := by
    intro k
    obtain ⟨d, hd⟩ := (g k).property 0
    simpa using hd
  obtain ⟨N, hN⟩ := hT b fun k => hf k _
  rw [seqProd_eq_listProd_zero] at hN
  exact haccne (N + 1) (by rw [haccseq]; exact hN)

end PolyTNilpotent

end DartLean.Amitsur
