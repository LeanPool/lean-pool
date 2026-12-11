/-
Copyright (c) 2026 Michel Hua, GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua, GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.IntervalCases

/-!
# The generic Vandermonde product and the generic discriminant

Adapted and generalized from GrothendieckArchivesProofs.

Let `Dₘ = ∏_{i < j} (Xᵢ − Xⱼ)` in `R[X₀, …, X_{m−1}]`. A permutation multiplies `Dₘ` by its sign,
so `Dₘ²`, the generic discriminant, is symmetric, and so is `Dₘ` itself when `2 = 0` in `R`.

Over a domain `K`, `Dₘ` is a product of the pairwise non-associated primes `Xᵢ − Xⱼ`, which a
permutation of the variables permutes transitively. Hence a symmetric divisor of `Dₘ` is a unit or
an associate of `Dₘ`. A symmetric divisor of `Dₘ²` is a unit, an associate of `Dₘ²`, or, if
`2 ≠ 0`, impossible to be an associate of `Dₘ`, since a transposition negates `Dₘ`. Through the
fundamental theorem of symmetric polynomials `K[e₁, …, eₘ] ≃ K[X]^{Sₘ}`, for `m ≥ 2`:

* the generic discriminant is irreducible as a polynomial in the elementary symmetric polynomials
  when `2 ≠ 0` in `K`;
* the Vandermonde product itself is irreducible as a polynomial in the elementary symmetric
  polynomials when `2 = 0` in `K`.

## Main definitions

* `MvPolynomial.vandermonde m R`: the product `∏_{i < j} (Xᵢ − Xⱼ)` in `MvPolynomial (Fin m) R`.

## Main statements

* `MvPolynomial.rename_vandermonde`: a permutation `σ` multiplies `Dₘ` by `sign σ`.
* `MvPolynomial.isSymmetric_vandermonde_sq`, `MvPolynomial.isSymmetric_vandermonde`: `Dₘ²` is
  symmetric, and `Dₘ` is symmetric when `2 = 0`.
* `MvPolynomial.prime_X_sub_X`: `Xᵢ − Xⱼ` is prime over a domain.
* `MvPolynomial.isUnit_or_associated_vandermonde_of_dvd` and
  `MvPolynomial.isUnit_or_associated_vandermonde_sq_of_dvd`: the symmetric divisors of `Dₘ` and,
  when `2 ≠ 0`, of `Dₘ²`.
* `MvPolynomial.irreducible_esymmAlgEquiv_symm_vandermonde_sq` and
  `MvPolynomial.irreducible_esymmAlgEquiv_symm_vandermonde`: irreducibility in `K[e₁, …, eₘ]`.
-/

public section

open Finset

/-- A divisor of a product of primes is associated to a subproduct. -/
theorem Finset.exists_subset_associated_prod_of_dvd {ι M : Type*} [CommMonoidWithZero M]
    [IsCancelMulZero M] (π : ι → M) (s : Finset ι) (hπ : ∀ i ∈ s, Prime (π i)) {p : M}
    (h : p ∣ ∏ i ∈ s, π i) : ∃ t ⊆ s, Associated p (∏ i ∈ t, π i) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨∅, subset_rfl, by simpa [associated_one_iff_isUnit] using isUnit_of_dvd_one h⟩
  | insert a s has ih =>
    rw [prod_insert has] at h
    obtain ⟨c, hc⟩ := h
    have hpa := hπ a (mem_insert_self a s)
    have hs : ∀ i ∈ s, Prime (π i) := fun i hi => hπ i (mem_insert_of_mem hi)
    have ha0 := hpa.ne_zero
    rcases hpa.dvd_or_dvd ⟨_, hc.symm⟩ with ⟨p', rfl⟩ | ⟨c', rfl⟩
    · obtain ⟨t, hts, ht⟩ := ih hs (p := p') ⟨c, mul_left_cancel₀ ha0 (by rw [hc, mul_assoc])⟩
      refine ⟨insert a t, insert_subset_insert a hts, ?_⟩
      rw [prod_insert fun hat => has (hts hat)]
      exact ht.mul_left (π a)
    · obtain ⟨t, hts, ht⟩ := ih hs (p := p) ⟨c', mul_left_cancel₀ ha0 (by rw [hc, mul_left_comm])⟩
      exact ⟨t, hts.trans (subset_insert a s), ht⟩

/-- An affine change of variables `x ↦ a x + b` multiplies `∏_{i < j} (xᵢ − xⱼ)` by
`a ^ (m choose 2)`. -/
theorem Fin.prod_prod_Ioi_affine {S : Type*} [CommRing S] {m : ℕ} (r : Fin m → S) (a b : S) :
    ∏ i : Fin m, ∏ j ∈ Ioi i, ((a * r i + b) - (a * r j + b)) =
      a ^ m.choose 2 * ∏ i : Fin m, ∏ j ∈ Ioi i, (r i - r j) := by
  have h : ∀ i j, (a * r i + b) - (a * r j + b) = a * (r i - r j) := fun _ _ => by ring
  have hc : ∑ i : Fin m, #(Ioi i) = m.choose 2 := by
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun i => m - 1 - i), sum_range_reflect (fun i => i),
      sum_range_id, Nat.choose_two_right]
  simp only [h, prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum, hc]

namespace MvPolynomial

variable (m : ℕ) (R : Type*) [CommRing R]

/-- The generic Vandermonde product `∏_{i < j} (Xᵢ − Xⱼ)`. -/
noncomputable def vandermonde : MvPolynomial (Fin m) R := ∏ i : Fin m, ∏ j ∈ Ioi i, (X i - X j)

theorem vandermonde_eq_det : vandermonde m R =
    (-1) ^ m.choose 2 * (Matrix.vandermonde (X : Fin m → MvPolynomial (Fin m) R)).det := by
  have h := Fin.prod_prod_Ioi_affine (S := MvPolynomial (Fin m) R) (fun i => X i) (-1) 0
  have hl : ∏ i : Fin m, ∏ j ∈ Ioi i, ((-1 * X i + 0) - (-1 * X j + 0)) =
      ∏ i : Fin m, ∏ j ∈ Ioi i, ((X j : MvPolynomial (Fin m) R) - X i) :=
    prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring
  rw [Matrix.det_vandermonde, ← hl, h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul, vandermonde]

/-- A permutation of the variables multiplies the Vandermonde product by its sign. -/
theorem rename_vandermonde (σ : Equiv.Perm (Fin m)) :
    rename σ (vandermonde m R) =
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) R) * vandermonde m R := by
  rw [vandermonde_eq_det, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
  have : (rename σ).mapMatrix (Matrix.vandermonde (X : Fin m → MvPolynomial (Fin m) R)) =
      (Matrix.vandermonde X).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde_apply]
  rw [this, Matrix.det_permute]
  ring

/-- A transposition of two variables negates the Vandermonde product. -/
theorem rename_swap_vandermonde {i j : Fin m} (h : i ≠ j) :
    rename (Equiv.swap i j) (vandermonde m R) = -vandermonde m R := by
  rw [rename_vandermonde, Equiv.Perm.sign_swap h]; simp

/-- If `2 = 0` in `R`, the Vandermonde product is symmetric. -/
theorem isSymmetric_vandermonde (h2 : (2 : R) = 0) : (vandermonde m R).IsSymmetric := fun σ => by
  have h : (-1 : MvPolynomial (Fin m) R) = 1 := by
    rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, ← map_ofNat C, h2, map_zero]
  rw [rename_vandermonde]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, h]

/-- The generic discriminant `∏_{i < j} (Xᵢ − Xⱼ)²`, the square of the Vandermonde product, is
symmetric. -/
theorem isSymmetric_vandermonde_sq : (vandermonde m R ^ 2).IsSymmetric := fun σ => by
  rw [map_pow, rename_vandermonde, mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

theorem vandermonde_sq : vandermonde m R ^ 2 = ∏ i : Fin m, ∏ j ∈ Ioi i, (X i - X j) ^ 2 := by
  simp [vandermonde, prod_pow]

section Domain

variable {m} {K : Type*} [CommRing K] [IsDomain K]

/-- Over a domain, `Xᵢ − Xⱼ` is prime for `i ≠ j`: it is the image of `Xᵢ` under the
automorphism `Xᵢ ↦ Xᵢ − Xⱼ`. -/
theorem prime_X_sub_X {i j : Fin m} (h : i ≠ j) : Prime (X i - X j : MvPolynomial (Fin m) K) := by
  classical
  let f : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
    aeval fun x => if x = i then X i - X j else X x
  let g : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
    aeval fun x => if x = i then X i + X j else X x
  have h2 : j ≠ i := Ne.symm h
  let e : MvPolynomial (Fin m) K ≃ₐ[K] MvPolynomial (Fin m) K :=
    AlgEquiv.ofAlgHom f g
      (algHom_ext fun x => by by_cases hx : x = i <;> simp [f, g, hx, h2])
      (algHom_ext fun x => by by_cases hx : x = i <;> simp [f, g, hx, h2])
  have : e (X i) = X i - X j := by simp [e, f]
  rw [← this]
  exact (MulEquiv.prime_iff e.toMulEquiv).2 prime_X

/-- The pairs `i < j`. -/
private def pairs (m : ℕ) : Finset (Fin m × Fin m) := univ.filter fun q => q.1 < q.2

private theorem pairs_ne {q : Fin m × Fin m} (hq : q ∈ pairs m) : q.1 ≠ q.2 := by
  simp only [pairs, mem_filter] at hq; exact hq.2.ne

/-- The factor `Xᵢ − Xⱼ` of a pair `(i, j)`. -/
private noncomputable def fac (q : Fin m × Fin m) : MvPolynomial (Fin m) K := X q.1 - X q.2

omit [IsDomain K] in
private theorem vandermonde_eq_prod_pairs : vandermonde m K = ∏ q ∈ pairs m, fac q := by
  rw [pairs, prod_filter, Fintype.prod_prod_type, vandermonde]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter]
  exact prod_congr (by ext j; simp) fun _ _ => rfl

private theorem prime_fac {q : Fin m × Fin m} (hq : q ∈ pairs m) :
    Prime (fac q : MvPolynomial (Fin m) K) :=
  prime_X_sub_X (pairs_ne hq)

/-- If `Xₖ − Xₗ ∣ Xₐ − X_b` for pairs `k < l` and `a < b`, the pairs are equal: substitute `Xₗ`
for `Xₖ`. -/
private theorem eq_of_fac_dvd {q q' : Fin m × Fin m} (hq : q ∈ pairs m) (hq' : q' ∈ pairs m)
    (h : (fac q : MvPolynomial (Fin m) K) ∣ fac q') : q = q' := by
  classical
  simp only [pairs, mem_filter, mem_univ, true_and] at hq hq'
  let φ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
    aeval fun x => if x = q.1 then X q.2 else X x
  have h0 : φ (fac q) = 0 := by simp [φ, fac]
  obtain ⟨c, hc⟩ := h
  have e := congrArg φ hc
  rw [map_mul, h0, zero_mul] at e
  simp only [φ, fac, map_sub, aeval_X] at e
  have hne1 : q'.1 ≠ q'.2 := hq'.ne
  split_ifs at e with h1 h2 h2 <;> rw [sub_eq_zero, X_inj] at e
  · exact absurd (h1.trans h2.symm) hne1
  · exact Prod.ext h1.symm e
  · rw [e, h2] at hq'; exact absurd hq' (lt_asymm hq)
  · exact absurd e hne1

/-- Two pairs `i < j` and `k < l` are related by a permutation. -/
private theorem exists_perm_pair {q q' : Fin m × Fin m} (hq : q ∈ pairs m) (hq' : q' ∈ pairs m) :
    ∃ σ : Equiv.Perm (Fin m), σ q.1 = q'.1 ∧ σ q.2 = q'.2 := by
  classical
  let σ := Equiv.swap q.1 q'.1
  have h1 : q'.1 ≠ σ q.2 := fun h => pairs_ne hq (σ.injective (by simp [σ, ← h]))
  refine ⟨Equiv.swap (σ q.2) q'.2 * σ, ?_, by simp⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne h1 (pairs_ne hq')

omit [IsDomain K] in
private theorem rename_fac {σ : Equiv.Perm (Fin m)} {q q' : Fin m × Fin m} (h1 : σ q.1 = q'.1)
    (h2 : σ q.2 = q'.2) : rename σ (fac q : MvPolynomial (Fin m) K) = fac q' := by
  simp [fac, h1, h2]

private theorem mem_pairs_zero_one (hm : 2 ≤ m) :
    ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin m × Fin m) ∈ pairs m := by
  simp only [pairs, mem_filter, mem_univ, true_and]; exact Fin.mk_lt_mk.2 zero_lt_one

theorem vandermonde_ne_zero : vandermonde m K ≠ 0 := by
  rw [vandermonde_eq_prod_pairs]; exact prod_ne_zero_iff.2 fun q hq => (prime_fac hq).ne_zero

theorem not_isUnit_vandermonde (hm : 2 ≤ m) : ¬IsUnit (vandermonde m K) := fun hu => by
  refine (prime_fac (K := K) (mem_pairs_zero_one hm)).not_isUnit (isUnit_of_dvd_unit ?_ hu)
  rw [vandermonde_eq_prod_pairs]; exact dvd_prod_of_mem _ (mem_pairs_zero_one hm)

/-- Over a domain, a symmetric divisor of the Vandermonde product is a unit or an associate of
it: it contains either none or all of the primes `Xᵢ − Xⱼ`. -/
theorem isUnit_or_associated_vandermonde_of_dvd {p : MvPolynomial (Fin m) K}
    (hp : p.IsSymmetric) (hd : p ∣ vandermonde m K) :
    IsUnit p ∨ Associated p (vandermonde m K) := by
  classical
  rw [vandermonde_eq_prod_pairs] at hd ⊢
  obtain ⟨t, hts, ht⟩ :=
    Finset.exists_subset_associated_prod_of_dvd fac (pairs m) (fun q hq => prime_fac hq) hd
  have key : ∀ q ∈ t, ∀ q' ∈ pairs m, q' ∈ t := by
    intro q hq q' hq'
    by_contra hn
    obtain ⟨σ, h1, h2⟩ := exists_perm_pair (hts hq) hq'
    have hdvd : (fac q' : MvPolynomial (Fin m) K) ∣ ∏ x ∈ t, fac x := by
      have e1 := ht.map (rename σ)
      rw [hp σ] at e1
      refine (Dvd.dvd.trans ?_ e1.symm.dvd).trans ht.dvd
      rw [map_prod]
      exact rename_fac (K := K) h1 h2 ▸ dvd_prod_of_mem _ hq
    obtain ⟨x, hx, hdx⟩ := (prime_fac hq').exists_mem_finset_dvd hdvd
    exact hn (eq_of_fac_dvd hq' (hts hx) hdx ▸ hx)
  rcases t.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact .inl (associated_one_iff_isUnit.1 (by simpa using ht))
  · exact .inr (by rwa [Subset.antisymm hts fun q' hq' => key q hq q' hq'] at ht)

/-- The multiplicity of `Xₖ − Xₗ` in `Xₐ − X_b`, for pairs `k < l` and `a < b`. -/
private theorem emultiplicity_fac {q q' : Fin m × Fin m} (hq : q ∈ pairs m) (hq' : q' ∈ pairs m) :
    emultiplicity (fac q : MvPolynomial (Fin m) K) (fac q') = if q' = q then 1 else 0 := by
  split_ifs with h
  · subst h; simpa using emultiplicity_pow_self_of_prime (prime_fac (K := K) hq') 1
  · exact emultiplicity_eq_zero.2 fun hd => h (eq_of_fac_dvd hq hq' hd).symm

/-- If `2 ≠ 0` in the domain `K` and `m ≥ 2`, a symmetric divisor of the generic discriminant
`Dₘ²` is a unit or an associate of `Dₘ²`. All the primes `Xᵢ − Xⱼ` occur in it with the same
multiplicity, and multiplicity one is excluded because a transposition negates `Dₘ`. -/
theorem isUnit_or_associated_vandermonde_sq_of_dvd (h2 : (2 : K) ≠ 0) (hm : 2 ≤ m)
    {p : MvPolynomial (Fin m) K} (hp : p.IsSymmetric) (hd : p ∣ vandermonde m K ^ 2) :
    IsUnit p ∨ Associated p (vandermonde m K ^ 2) := by
  classical
  have hpr : ∀ q ∈ pairs m, Prime (fac q : MvPolynomial (Fin m) K) := fun q hq => prime_fac hq
  set s := pairs m ×ˢ (univ : Finset (Fin 2))
  have hs : vandermonde m K ^ 2 = ∏ x ∈ s, (fac x.1 : MvPolynomial (Fin m) K) := by
    rw [prod_product, vandermonde_eq_prod_pairs, ← prod_pow]
    exact prod_congr rfl fun q _ => by simp [sq]
  rw [hs] at hd
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_associated_prod_of_dvd
    (fun x : (Fin m × Fin m) × Fin 2 => fac x.1) s (fun x hx => hpr x.1 (mem_product.1 hx).1) hd
  -- the multiplicity of `fac q` in `p` is the number of copies of `q` in `t`
  let c : Fin m × Fin m → ℕ := fun q => #(t.filter fun x => x.1 = q)
  have hmult : ∀ q ∈ pairs m, emultiplicity (fac q : MvPolynomial (Fin m) K) p = c q := by
    intro q hq
    rw [emultiplicity_eq_of_associated_right ht, Finset.emultiplicity_prod (hpr q hq)]
    rw [sum_congr rfl fun x hx => emultiplicity_fac hq (mem_product.1 (hts hx)).1, sum_ite,
      sum_const_zero, add_zero, sum_const, nsmul_one]
  -- by symmetry, the multiplicity does not depend on the pair
  have hconst : ∀ q ∈ pairs m, ∀ q' ∈ pairs m, c q = c q' := by
    intro q hq q' hq'
    obtain ⟨σ, h1, h2⟩ := exists_perm_pair hq hq'
    have := emultiplicity_map_eq (renameEquiv K σ) (a := (fac q : MvPolynomial (Fin m) K)) (b := p)
    rw [renameEquiv_apply, rename_fac h1 h2, renameEquiv_apply, hp σ, hmult q' hq',
      hmult q hq] at this
    exact_mod_cast this.symm
  have hq0 := mem_pairs_zero_one (m := m) hm
  set k := c (⟨0, by omega⟩, ⟨1, by omega⟩)
  -- `p` is associated to `Dₘ ^ k`
  have hprod : ∏ x ∈ t, (fac x.1 : MvPolynomial (Fin m) K) = vandermonde m K ^ k := by
    rw [← prod_fiberwise_of_maps_to (g := Prod.fst) (t := pairs m)
      fun x hx => (mem_product.1 (hts hx)).1, vandermonde_eq_prod_pairs, ← prod_pow]
    refine prod_congr rfl fun q hq => ?_
    rw [prod_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], prod_const]
    congr 1
    exact hconst q hq _ hq0
  rw [hprod] at ht
  have hk : k ≤ 2 := by
    have : t.filter (fun x => x.1 = (⟨0, by omega⟩, ⟨1, by omega⟩)) ⊆
        ({(⟨0, by omega⟩, ⟨1, by omega⟩)} : Finset (Fin m × Fin m)) ×ˢ univ := fun x hx => by
      simp only [mem_filter] at hx; exact mem_product.2 ⟨mem_singleton.2 hx.2, mem_univ _⟩
    simpa using card_le_card this
  interval_cases hk' : k
  · exact .inl (associated_one_iff_isUnit.1 (by simpa using ht))
  · -- `k = 1` is impossible: `p = Dₘ v` with `v` constant, and a transposition negates `Dₘ`
    exfalso
    obtain ⟨u, hu⟩ := ht.symm
    obtain ⟨r, hr, hur⟩ := (isUnit_iff_eq_C_of_isReduced).1 u.isUnit
    have hpv : p = vandermonde m K * C r := by rw [← hur, ← hu, pow_one]
    have e := hp (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
    rw [hpv, map_mul, rename_swap_vandermonde m K (by simp [Fin.ext_iff]), rename_C, neg_mul,
      neg_eq_iff_add_eq_zero, ← two_mul] at e
    have hC : (C r : MvPolynomial (Fin m) K) ≠ 0 :=
      (map_ne_zero_iff _ (C_injective _ _)).2 hr.ne_zero
    have h2' : (2 : MvPolynomial (Fin m) K) ≠ 0 := by
      rw [← map_ofNat C 2]; exact (map_ne_zero_iff _ (C_injective _ _)).2 h2
    exact mul_ne_zero h2' (mul_ne_zero vandermonde_ne_zero hC) e
  · exact .inr ht

/-- A symmetric polynomial `D` that is not a unit and has a unit factor in every factorisation
`D = a b` with `a` symmetric is irreducible as a polynomial in the elementary symmetric
polynomials. -/
theorem irreducible_esymmAlgEquiv_symm {D : MvPolynomial (Fin m) K} (hD : D.IsSymmetric)
    (hnu : ¬IsUnit D) (hfac : ∀ a b : MvPolynomial (Fin m) K, a.IsSymmetric → D = a * b →
      IsUnit a ∨ IsUnit b) :
    Irreducible ((esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm ⟨D, hD⟩) := by
  set e := esymmAlgEquiv (Fin m) K (Fintype.card_fin m)
  -- an element whose image is a unit of the ambient polynomial ring is a unit
  have back : ∀ x, IsUnit ((e x : symmetricSubalgebra (Fin m) K) : MvPolynomial (Fin m) K) →
      IsUnit x := fun x hx => by
    obtain ⟨r, hr, h⟩ := (isUnit_iff_eq_C_of_isReduced).1 hx
    have : e x = algebraMap K _ r := Subtype.ext (by rw [h]; rfl)
    rw [← e.symm_apply_apply x, this, AlgEquiv.commutes]
    exact hr.map _
  refine ⟨fun hu => hnu ?_, fun a b hab => ?_⟩
  · simpa using hu.map ((symmetricSubalgebra (Fin m) K).val.comp e.toAlgHom)
  · have h := congrArg (fun x => ((e x : symmetricSubalgebra (Fin m) K) : MvPolynomial (Fin m) K))
      hab
    simp only [AlgEquiv.apply_symm_apply, map_mul, Subalgebra.coe_mul] at h
    rcases hfac _ _ (e a).property h with h' | h'
    · exact .inl (back a h')
    · exact .inr (back b h')

/-- **The generic discriminant is irreducible.** If `2 ≠ 0` in the domain `K` and `m ≥ 2`, the
discriminant `∏_{i < j} (Xᵢ − Xⱼ)²`, written as a polynomial in the elementary symmetric
polynomials, is irreducible in `K[e₁, …, eₘ]`. -/
theorem irreducible_esymmAlgEquiv_symm_vandermonde_sq (h2 : (2 : K) ≠ 0) (hm : 2 ≤ m) :
    Irreducible ((esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm
      ⟨vandermonde m K ^ 2, isSymmetric_vandermonde_sq m K⟩) := by
  refine irreducible_esymmAlgEquiv_symm _
    (fun hu => not_isUnit_vandermonde hm (isUnit_of_dvd_unit (dvd_pow_self _ two_ne_zero) hu))
    fun a b ha hab => ?_
  rcases isUnit_or_associated_vandermonde_sq_of_dvd h2 hm ha ⟨b, hab⟩ with h | ⟨u, hu⟩
  · exact .inl h
  · refine .inr ?_
    have ha0 : a ≠ 0 := by
      rintro rfl; rw [zero_mul] at hab; exact pow_ne_zero 2 vandermonde_ne_zero hab
    exact (mul_left_cancel₀ ha0 (by rw [← hab, hu]) : b = u) ▸ u.isUnit

/-- **The generic Vandermonde product is irreducible in characteristic two.** If `2 = 0` in the
domain `K` and `m ≥ 2`, the symmetric polynomial `∏_{i < j} (Xᵢ − Xⱼ)`, written as a polynomial in
the elementary symmetric polynomials, is irreducible in `K[e₁, …, eₘ]`. -/
theorem irreducible_esymmAlgEquiv_symm_vandermonde (h2 : (2 : K) = 0) (hm : 2 ≤ m) :
    Irreducible ((esymmAlgEquiv (Fin m) K (Fintype.card_fin m)).symm
      ⟨vandermonde m K, isSymmetric_vandermonde m K h2⟩) := by
  refine irreducible_esymmAlgEquiv_symm _ (not_isUnit_vandermonde hm) fun a b ha hab => ?_
  rcases isUnit_or_associated_vandermonde_of_dvd ha ⟨b, hab⟩ with h | ⟨u, hu⟩
  · exact .inl h
  · refine .inr ?_
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact vandermonde_ne_zero hab
    exact (mul_left_cancel₀ ha0 (by rw [← hab, hu]) : b = u) ▸ u.isUnit

end Domain

end MvPolynomial
