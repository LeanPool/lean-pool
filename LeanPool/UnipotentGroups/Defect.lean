/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.FieldTheory.Perfect

/-!
# The defect of additivity in a polynomial algebra

Let `A` be the coordinate ring of a smooth connected unipotent group `G` over an algebraically
closed field `k`; it is a domain. Write `∂x = Δx - x ⊗ 1 - 1 ⊗ x` for the defect of additivity of
an element `x` of `A`. The proof that `G` is a successive extension of groups `𝔾_a` builds Hopf
subalgebras `k = B_0 ⊂ B_1 ⊂ ⋯` of `A` with `B_(i+1) = B_i[a_i]`, where `a_i` is transcendental over
`B_i` and `∂a_i ∈ B_i ⊗ B_i`; then `Spec B_(i+1) → Spec B_i` is a quotient with kernel `𝔾_a`.

## Outline of the proof

The length of the tower is bounded by the dimension of `G`, and one needs `B_n = A` at the end. This
is false for an arbitrary choice of the `a_i`: the kernel of `G → Spec B_i` has to be smooth and
connected. The condition used here is that `B = B_i` is *saturated*: an element `c` of `A` with
`∂c ∈ B ⊗ B` which is algebraic over `B` is in `B`.

* As `G` is unipotent, if `B ≠ A` there is `a ∈ A` not in `B` with `∂a ∈ B ⊗ B`. If `B` is
  saturated, `a` is transcendental over `B`.
* An element `c` with `∂c ∈ B ⊗ B` which is algebraic over `B` satisfies a relation
  `c ^ (p ^ m) + ∑_(i < m) γ_i c ^ (p ^ i) ∈ B` with `γ_i ∈ k`.
* Let `M` be the set of the `c ∈ A` with `∂c ∈ B ⊗ B`. One chooses `a` in `M` such that every
  `c ∈ M` with `∑ γ_i c ^ (p ^ i) ∈ B + ∑ k a ^ (p ^ j)` is itself in `B + ∑ k a ^ (p ^ j)`. The
  Euclidean algorithm for additive polynomials reduces this to a maximal degree, which exists as
  `A` is of finite type.
* Then `B[a]` is saturated. This is the theorem of this file: if `∂c = φ` has coefficients in
  `B[a]` and `∑ γ_i c ^ (p ^ i) = b ∈ B[a]`, there is `g ∈ B[a]` with `∂(c - g) ∈ B ⊗ B`. Indeed
  `∂b = ∑ γ_i φ ^ (p ^ i)`. Let `β a ^ e` be the leading term of `b`. Comparing the terms of highest
  degree in the two variables `a ⊗ 1` and `1 ⊗ a`, either `Δβ (X + Y) ^ e = (β ⊗ 1) X ^ e +
  (1 ⊗ β) Y ^ e`, and then `β` is constant and `e` is a power of `p`, or the left hand side is a
  `p ^ m`-th power, and then so are `β` and `a ^ e`. In both cases `β a ^ e = g ^ (p ^ m)` with `g`
  in `B[a]`, unless `φ ∈ B ⊗ B` already, and one replaces `c` by `c - g`, which lowers `e`.

## Main results

* `exists_sub_defect_mem`: the last point.
* `mem_additive_of_defect_mem`: the elements `b` of `B[a]` with `∂b ∈ B ⊗ B` are the
  `β + ∑ γ_i a ^ (p ^ i)`, with `β` in `B` and `γ_i` in `k`.
-/

@[expose] public section

namespace LeanPool.UnipotentGroups

open TensorProduct Coalgebra Polynomial

universe u

section Defect

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- The defect of additivity `Δx - x ⊗ 1 - 1 ⊗ x`, for a morphism of algebras `Δ`. -/
noncomputable def defect (Δ : A →ₐ[k] A ⊗[k] A) : A →ₗ[k] A ⊗[k] A :=
  Δ.toLinearMap - (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap -
    (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap

theorem defect_apply (Δ : A →ₐ[k] A ⊗[k] A) (x : A) : defect Δ x = Δ x - x ⊗ₜ 1 - 1 ⊗ₜ x := rfl

theorem defect_pow (Δ : A →ₐ[k] A ⊗[k] A) (p : ℕ) [Fact p.Prime] [CharP k p] (m : ℕ) (x : A) :
    defect Δ (x ^ p ^ m) = defect Δ x ^ p ^ m := by
  cases subsingleton_or_nontrivial (A ⊗[k] A) with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    have : CharP (A ⊗[k] A) p := charP_of_injective_algebraMap (algebraMap k _).injective p
    rw [defect_apply, defect_apply, sub_pow_char_pow, sub_pow_char_pow, map_pow,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]

/-- The additive relations are transported to the defects. -/
theorem defect_sum (Δ : A →ₐ[k] A ⊗[k] A) (p : ℕ) [Fact p.Prime] [CharP k p] (m : ℕ) (c : ℕ → k)
    (x : A) : defect Δ (∑ i ∈ Finset.range m, c i • x ^ p ^ i) =
      ∑ i ∈ Finset.range m, c i • defect Δ x ^ p ^ i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, defect_pow]

end Defect

section Degree

variable (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B]

/-- The inclusion of `B ⊗ B` in `B[X] ⊗ B[X]`. -/
noncomputable def incl : B ⊗[k] B →ₐ[k] B[X] ⊗[k] B[X] :=
  Algebra.TensorProduct.map (Algebra.ofId B B[X] |>.restrictScalars k)
    (Algebra.ofId B B[X] |>.restrictScalars k)

theorem incl_tmul (x y : B) : incl k B (x ⊗ₜ y) = C x ⊗ₜ C y := rfl

/-- `B[X] ⊗ B[X]` as an algebra of polynomials in two variables over `B ⊗ B`: the first variable
is the inner one. -/
noncomputable def bivar : B[X] ⊗[k] B[X] →ₐ[k] (B ⊗[k] B)[X][X] :=
  Algebra.TensorProduct.lift
    (aevalTower ((CAlgHom.comp CAlgHom).comp Algebra.TensorProduct.includeLeft) (C X))
    (aevalTower ((CAlgHom.comp CAlgHom).comp Algebra.TensorProduct.includeRight) X)
    fun _ _ ↦ Commute.all _ _

/-- The inverse of `bivar`. -/
noncomputable def bivarInv : (B ⊗[k] B)[X][X] →ₐ[k] B[X] ⊗[k] B[X] :=
  aevalTower (aevalTower (incl k B) (X ⊗ₜ 1)) (1 ⊗ₜ X)

variable {B}

theorem bivar_C_left (x : B) : bivar k B (C x ⊗ₜ 1) = C (C (x ⊗ₜ 1)) := by
  simp [bivar]

theorem bivar_C_right (x : B) : bivar k B (1 ⊗ₜ C x) = C (C (1 ⊗ₜ x)) := by
  simp [bivar]

theorem bivar_X_left : bivar k B (X ⊗ₜ 1) = C X := by simp [bivar]

theorem bivar_X_right : bivar k B (1 ⊗ₜ X) = X := by simp [bivar]

theorem bivar_incl (s : B ⊗[k] B) : bivar k B (incl k B s) = C (C s) := by
  have : (bivar k B).comp (incl k B) = CAlgHom.comp CAlgHom := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun x ↦ ?_) (AlgHom.ext fun x ↦ ?_)
    · exact bivar_C_left k x
    · exact bivar_C_right k x
  exact AlgHom.congr_fun this s

theorem bivarInv_C_C (s : B ⊗[k] B) : bivarInv k B (C (C s)) = incl k B s := by simp [bivarInv]

theorem bivarInv_C_X : bivarInv k B (C X) = X ⊗ₜ 1 := by simp [bivarInv]

theorem bivarInv_X : bivarInv k B X = 1 ⊗ₜ X := by simp [bivarInv]

theorem polyAlgHom_ext {R : Type*} [CommRing R] [Algebra k R] {f g : B[X] →ₐ[k] R}
    (h : ∀ x, f (C x) = g (C x)) (hX : f X = g X) : f = g :=
  algHom_ext' (AlgHom.ext h) hX

theorem bivarInv_bivar (φ : B[X] ⊗[k] B[X]) : bivarInv k B (bivar k B φ) = φ := by
  have : (bivarInv k B).comp (bivar k B) = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext (polyAlgHom_ext k (fun x ↦ ?_) ?_)
      (polyAlgHom_ext k (fun x ↦ ?_) ?_)
    · change bivarInv k B (bivar k B (C x ⊗ₜ 1)) = C x ⊗ₜ 1
      rw [bivar_C_left, bivarInv_C_C, incl_tmul, map_one]
    · change bivarInv k B (bivar k B (X ⊗ₜ 1)) = X ⊗ₜ 1
      rw [bivar_X_left, bivarInv_C_X]
    · change bivarInv k B (bivar k B (1 ⊗ₜ C x)) = 1 ⊗ₜ C x
      rw [bivar_C_right, bivarInv_C_C, incl_tmul, map_one]
    · change bivarInv k B (bivar k B (1 ⊗ₜ X)) = 1 ⊗ₜ X
      rw [bivar_X_right, bivarInv_X]
  exact AlgHom.congr_fun this φ

/-- If `B ⊗ B` is a domain, so is `B[X] ⊗ B[X]`. -/
theorem isDomain_poly [IsDomain (B ⊗[k] B)] : IsDomain (B[X] ⊗[k] B[X]) :=
  Function.Injective.isDomain (bivar k B).toRingHom
    (Function.LeftInverse.injective (bivarInv_bivar k))

variable (B) in
/-- `B[X] ⊗ B[X]` as an algebra of polynomials in a variable `Z` which counts the total degree:
the first variable is sent to `X Z`, the second one to `Z`. -/
noncomputable def tot : B[X] ⊗[k] B[X] →ₐ[k] (B ⊗[k] B)[X][X] :=
  (aevalTower (aevalTower (CAlgHom.comp CAlgHom) (C X * X)) X).comp (bivar k B)

theorem tot_X_left : tot k B (X ⊗ₜ 1) = C X * X := by
  rw [tot, AlgHom.comp_apply, bivar_X_left]; simp

theorem tot_X_right : tot k B (1 ⊗ₜ X) = X := by
  rw [tot, AlgHom.comp_apply, bivar_X_right]; simp

theorem tot_incl (s : B ⊗[k] B) : tot k B (incl k B s) = C (C s) := by
  rw [tot, AlgHom.comp_apply, bivar_incl]; simp

theorem coeff_tot (F : (B ⊗[k] B)[X][X]) (i j : ℕ) :
    ((tot k B (bivarInv k B F)).coeff (i + j)).coeff i = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [map_add, coeff_add, hF, hG]
  | monomial n G =>
    induction G using Polynomial.induction_on' with
    | add F G hF hG => simp only [map_add, coeff_add, hF, hG]
    | monomial l s =>
      have h1 : tot k B (bivarInv k B (monomial n (monomial l s))) =
          monomial (l + n) (monomial l s) := by
        simp only [← C_mul_X_pow_eq_monomial]
        rw [C_mul, C_pow]
        simp only [map_mul, map_pow, bivarInv_C_C, bivarInv_C_X, bivarInv_X, tot_incl,
          tot_X_left, tot_X_right, mul_pow, pow_add]
        ring
      rw [h1]
      by_cases hn : n = j
      · subst hn
        by_cases hl : l = i
        · subst hl
          rw [coeff_monomial_same, coeff_monomial_same,
            show (monomial n (monomial l s)).coeff n = monomial l s from coeff_monomial_same n _,
            coeff_monomial_same]
        · rw [coeff_monomial_of_ne _ (by lia), coeff_monomial_same,
            coeff_monomial_of_ne _ (by lia), coeff_zero]
      · rw [coeff_monomial_of_ne (n := n) _ (by lia), coeff_zero]
        by_cases hln : l + n = i + j
        · rw [hln, coeff_monomial_same, coeff_monomial_of_ne _ (by lia)]
        · rw [coeff_monomial_of_ne _ (by lia), coeff_zero]

/-- An element of total degree zero comes from `B ⊗ B`. -/
theorem mem_range_of_natDegree_tot {φ : B[X] ⊗[k] B[X]} (h : (tot k B φ).natDegree = 0) :
    φ ∈ (incl k B).range := by
  have h1 : bivar k B φ = C (C (((bivar k B φ).coeff 0).coeff 0)) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_))
    by_cases hij : i + j = 0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by lia
      simp
    · have h2 : (tot k B φ).coeff (i + j) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
      rw [← coeff_tot, bivarInv_bivar, h2, Polynomial.coeff_zero]
      by_cases hj : j = 0
      · subst hj
        rw [coeff_C_zero, coeff_C_of_ne_zero (by lia)]
      · rw [coeff_C_of_ne_zero hj, Polynomial.coeff_zero]
  refine ⟨((bivar k B φ).coeff 0).coeff 0, ?_⟩
  change incl k B _ = φ
  rw [← bivarInv_C_C, ← h1, bivarInv_bivar]

end Degree

section Leading

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]

/-- The top coefficient of the total degree of `f b`, for a morphism `f` with `f(X)` of degree
one. -/
theorem tot_algHom (f : B[X] →ₐ[k] B[X] ⊗[k] B[X]) (g : B →ₐ[k] B ⊗[k] B) (u : (B ⊗[k] B)[X])
    (s : B ⊗[k] B) (hC : ∀ x, f (C x) = incl k B (g x))
    (hX : tot k B (f X) = C u * X + C (C s)) (N : ℕ) (b : B[X]) (hb : b.natDegree ≤ N) :
    (tot k B (f b)).natDegree ≤ N ∧ (tot k B (f b)).coeff N = C (g (b.coeff N)) * u ^ N := by
  have h2 : (tot k B (f X)).natDegree ≤ 1 := hX ▸ natDegree_linear_le
  have h3 : (tot k B (f X)).coeff 1 = u := by
    rw [hX, coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_of_ne_zero one_ne_zero, add_zero]
  refine induction_with_natDegree_le (fun b ↦ (tot k B (f b)).natDegree ≤ N ∧
    (tot k B (f b)).coeff N = C (g (b.coeff N)) * u ^ N) N (by simp)
    (fun n x _ hn ↦ ?_) (fun p q _ _ hp hq ↦ ?_) b hb
  · have h4 : (tot k B (f X) ^ n).natDegree ≤ n :=
      (natDegree_pow_le_of_le n h2).trans (mul_one n).le
    have h5 : (tot k B (f X) ^ n).coeff n = u ^ n := by
      have := coeff_pow_of_natDegree_le (m := n) h2
      rwa [mul_one, h3] at this
    rw [map_mul, map_pow, map_mul, map_pow, hC, tot_incl]
    refine ⟨(natDegree_C_mul_le _ _).trans (h4.trans hn), ?_⟩
    rw [coeff_C_mul]
    rcases hn.eq_or_lt with rfl | h
    · rw [h5, coeff_C_mul, coeff_X_pow_self, mul_one]
    · rw [coeff_eq_zero_of_natDegree_lt (h4.trans_lt h), coeff_C_mul, coeff_X_pow,
        ite_eq_right h.ne', mul_zero, mul_zero, map_zero, C_0, zero_mul]
  · rw [map_add, map_add, coeff_add, hp.2, hq.2, coeff_add, map_add, C_add, add_mul]
    exact ⟨natDegree_add_le_of_degree_le hp.1 hq.1, rfl⟩

variable {Δ : B[X] →ₐ[k] B[X] ⊗[k] B[X]} {δ : B →ₐ[k] B ⊗[k] B} {s : B ⊗[k] B}

/-- The top coefficient of the total degree of the defect of additivity. -/
theorem tot_defect (hC : ∀ x, Δ (C x) = incl k B (δ x))
    (hX : Δ X = X ⊗ₜ 1 + 1 ⊗ₜ X + incl k B s) (N : ℕ) (b : B[X]) (hb : b.natDegree ≤ N) :
    (tot k B (defect Δ b)).natDegree ≤ N ∧
      (tot k B (defect Δ b)).coeff N =
        C (δ (b.coeff N)) * (X + 1) ^ N - C (b.coeff N ⊗ₜ 1) * X ^ N - C (1 ⊗ₜ b.coeff N) := by
  obtain ⟨h1, h2⟩ := tot_algHom Δ δ (X + 1) s hC (by
    rw [hX, map_add, map_add, tot_X_left, tot_X_right, tot_incl, C_add, C_1]; ring) N b hb
  obtain ⟨h3, h4⟩ := tot_algHom (k := k)
    (Algebra.TensorProduct.includeLeft : B[X] →ₐ[k] _) Algebra.TensorProduct.includeLeft X 0
    (fun x ↦ by simp [incl_tmul]) (by simpa using tot_X_left k) N b hb
  obtain ⟨h5, h6⟩ := tot_algHom (k := k)
    (Algebra.TensorProduct.includeRight : B[X] →ₐ[k] _) Algebra.TensorProduct.includeRight 1 0
    (fun x ↦ by simp [incl_tmul]) (by simpa using tot_X_right k) N b hb
  rw [one_pow, mul_one] at h6
  rw [defect_apply, map_sub, map_sub]
  exact ⟨(natDegree_sub_le_of_le (natDegree_sub_le_of_le h1 h3) h5).trans (by simp), by
    rw [coeff_sub, coeff_sub, h2]
    exact congrArg₂ _ (congrArg₂ _ rfl h4) h6⟩

variable (p : ℕ) [Fact p.Prime]

/-- The additive powers in characteristic `p`. -/
theorem exists_eq_pow_of_add_pow {R : Type*} [CommRing R] [CharP R p] {e : ℕ}
    (he : e ≠ 0) (h : (X + 1 : R[X]) ^ e = X ^ e + 1) : ∃ r, e = p ^ r := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd he p hp.ne_one
  refine ⟨r, ?_⟩
  have h1 : (X + 1 : R[X]) ^ n = X ^ n + 1 := by
    apply expand_injective (pow_pos hp.pos r)
    rw [map_pow, map_add, map_add, map_pow, expand_X, map_one, ← pow_mul, ← h, pow_mul,
      add_pow_char_pow, one_pow]
  by_cases h2 : n = 1
  · rw [h2, mul_one]
  · refine absurd ((CharP.cast_eq_zero_iff R p n).1 ?_) hn
    have h3 := congrArg (fun q : R[X] ↦ q.coeff 1) h1
    simpa [coeff_X_add_one_pow, coeff_X_pow, coeff_one, Ne.symm h2] using h3

variable [CharP k p]

/-- The evaluation at `-1` of the top coefficient. -/
theorem eval_lead (ε : B →ₐ[k] k) {β : B} {e : ℕ} (he : e ≠ 0) {L : (B ⊗[k] B)[X]}
    (h : C (δ β) * (X + 1) ^ e - C (β ⊗ₜ 1) * X ^ e - C (1 ⊗ₜ β) = L) :
    β * (-1) ^ e + algebraMap k B (ε β) =
      - Algebra.TensorProduct.lift (AlgHom.id k B) ((Algebra.ofId k B).comp ε)
        (fun _ _ ↦ Commute.all _ _) (L.eval (-1)) := by
  have h1 : L.eval (-1) = - ((β ⊗ₜ 1) * (-1) ^ e) - 1 ⊗ₜ β := by
    rw [← h]
    simp [he]
  rw [h1, map_sub, map_neg, map_mul, map_pow, map_neg, map_one, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, map_one, mul_one, one_mul]
  simp [Algebra.ofId_apply, add_comm]

/-- If the top coefficient vanishes, the leading coefficient is constant and the degree is a power
of `p`. -/
theorem lead_eq_zero (ε : B →ₐ[k] k) {β : B} (hβ : β ≠ 0) {e : ℕ} (he : e ≠ 0)
    (h : C (δ β) * (X + 1) ^ e - C (β ⊗ₜ 1) * X ^ e - C (1 ⊗ₜ β) = 0) :
    (∃ c : k, β = algebraMap k B c) ∧ ∃ r, e = p ^ r := by
  have h1 := eval_lead ε he h
  rw [eval_zero, map_zero, neg_zero] at h1
  have h2 : ((-1 : B) ^ e) * (-1) ^ e = 1 := by rw [← mul_pow]; simp
  have h3 : β = algebraMap k B (- (ε β) * (-1) ^ e) := by
    rw [map_mul, map_neg, map_pow, map_neg, map_one]
    linear_combination (-1) ^ e * h1 - β * h2
  generalize - (ε β) * (-1) ^ e = c at h3
  subst h3
  have hc : c ≠ 0 := fun hc ↦ hβ (by rw [hc, map_zero])
  have : Nontrivial (B ⊗[k] B) :=
    (Algebra.TensorProduct.lift ε ε fun _ _ ↦ Commute.all _ _).toRingHom.domain_nontrivial
  have : CharP (B ⊗[k] B) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  refine ⟨⟨c, rfl⟩, exists_eq_pow_of_add_pow p he (R := B ⊗[k] B) ?_⟩
  have h4 : (algebraMap k B c) ⊗ₜ[k] (1 : B) = algebraMap k (B ⊗[k] B) c := rfl
  have h5 : (1 : B) ⊗ₜ[k] (algebraMap k B c) = algebraMap k (B ⊗[k] B) c := by
    rw [← h4, Algebra.algebraMap_eq_smul_one, smul_tmul]
  rw [AlgHom.commutes, h4, h5] at h
  have h6 : C (algebraMap k (B ⊗[k] B) c⁻¹) * C (algebraMap k (B ⊗[k] B) c) = 1 := by
    rw [← C_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, C_1]
  linear_combination C (algebraMap k (B ⊗[k] B) c⁻¹) * h - ((X + 1) ^ e - X ^ e - 1) * h6

/-- The leading term is a `p ^ m`-th power. -/
theorem exists_root_lead [Nontrivial B] [PerfectRing k p] (ε : B →ₐ[k] k) {β : B} (hβ : β ≠ 0)
    {e : ℕ} (he : e ≠ 0) (m d : ℕ) (L : (B ⊗[k] B)[X])
    (h : C (δ β) * (X + 1) ^ e - C (β ⊗ₜ 1) * X ^ e - C (1 ⊗ₜ β) = L)
    (hL : (e = d * p ^ m ∧ ∃ l, L = l ^ p ^ m) ∨ (d * p ^ m < e ∧ d ≠ 0 ∧ L = 0)) :
    ∃ (β' : B) (f : ℕ), β' ^ p ^ m = β ∧ e = f * p ^ m := by
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  rcases hL with ⟨rfl, l, rfl⟩ | ⟨h1, h2, rfl⟩
  · have h1 := eval_lead ε he h
    obtain ⟨c, hc⟩ := (bijective_iterateFrobenius k p m).2 (ε β)
    rw [iterateFrobenius_def] at hc
    rw [eval_pow, map_pow, ← hc, map_pow, pow_mul] at h1
    generalize Algebra.TensorProduct.lift (AlgHom.id k B) ((Algebra.ofId k B).comp ε)
        (fun _ _ ↦ Commute.all _ _) (l.eval (-1)) = w at h1
    refine ⟨(- w - algebraMap k B c) * (-1) ^ d, d, ?_, rfl⟩
    have h2 : (((-1 : B) ^ d) ^ p ^ m) * ((-1) ^ d) ^ p ^ m = 1 := by
      rw [← mul_pow, ← mul_pow]; simp
    have h3 : (- w) ^ p ^ m = - w ^ p ^ m := by
      have := sub_pow_char_pow (p := p) (n := m) (0 : B) w
      rwa [zero_sub, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_sub] at this
    rw [mul_pow, sub_pow_char_pow, h3]
    linear_combination -((-1) ^ d) ^ p ^ m * h1 + β * h2
  · obtain ⟨⟨c, rfl⟩, r, rfl⟩ := lead_eq_zero p ε hβ he h
    obtain ⟨c, rfl⟩ := (bijective_iterateFrobenius k p m).2 c
    have h3 : p ^ m < p ^ r :=
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h2)).trans_lt h1
    have h4 : m ≤ r := ((Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).1 h3).le
    exact ⟨algebraMap k B c, p ^ (r - m), by rw [iterateFrobenius_def, map_pow],
      by rw [← pow_add, Nat.sub_add_cancel h4]⟩

omit [CharP k p] in
theorem natDegree_sum_lt {R : Type*} [CommRing R] [Algebra k R] (γ : ℕ → k) (T : R[X]) (m : ℕ)
    {N : ℕ} (hN : T.natDegree * p ^ m ≤ N) (hT : T.natDegree ≠ 0) :
    (∑ i ∈ Finset.range m, γ i • T ^ p ^ i).natDegree < N := by
  have hp : p.Prime := Fact.out
  have h0 : 0 < N := (Nat.mul_pos (Nat.pos_of_ne_zero hT) (pow_pos hp.pos m)).trans_le hN
  refine Nat.lt_of_le_pred h0 (natDegree_sum_le_of_forall_le _ _ fun i hi ↦ Nat.le_pred_of_lt ?_)
  refine (natDegree_smul_le _ _).trans_lt (natDegree_pow_le.trans_lt (lt_of_lt_of_le ?_ hN))
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt (Finset.mem_range.1 hi))
    (Nat.pos_of_ne_zero hT)

/-- **The main step**: over a perfect field `k` of characteristic `p`, let `B[X]` have a
comultiplication `Δ` with `ΔX - X ⊗ 1 - 1 ⊗ X` in `B ⊗ B`. If `φ` in `B[X] ⊗ B[X]` satisfies
`φ ^ (p ^ m) + ∑ γ_i φ ^ (p ^ i) = Δb - b ⊗ 1 - 1 ⊗ b`, then `φ` is, modulo `B ⊗ B`, the defect of
additivity of an element of `B[X]`. -/
theorem exists_sub_defect_mem [Nontrivial B] [IsDomain (B ⊗[k] B)] [PerfectRing k p]
    (ε : B →ₐ[k] k) (hC : ∀ x, Δ (C x) = incl k B (δ x))
    (hX : Δ X = X ⊗ₜ 1 + 1 ⊗ₜ X + incl k B s) (m : ℕ) (γ : ℕ → k) (n : ℕ) (b : B[X])
    (hb : b.natDegree ≤ n) (φ : B[X] ⊗[k] B[X])
    (h : φ ^ p ^ m + ∑ i ∈ Finset.range m, γ i • φ ^ p ^ i = defect Δ b) :
    ∃ g : B[X], φ - defect Δ g ∈ (incl k B).range := by
  have hp : p.Prime := Fact.out
  have hsum : ∀ φ : B[X] ⊗[k] B[X], tot k B (φ ^ p ^ m + ∑ i ∈ Finset.range m, γ i • φ ^ p ^ i) =
      tot k B φ ^ p ^ m + ∑ i ∈ Finset.range m, γ i • tot k B φ ^ p ^ i := fun φ ↦ by
    rw [map_add, map_pow, map_sum]
    simp_rw [map_smul, map_pow]
  induction n generalizing b φ with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    refine mem_range_of_natDegree_tot k ?_
    by_contra hd
    have h1 := (tot_defect hC hX 0 b hb).1
    rw [← h, hsum] at h1
    have h2 := natDegree_sum_lt (k := k) p γ (tot k B φ) m le_rfl hd
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_pow, mul_comm]),
      natDegree_pow] at h1
    exact absurd (Nat.le_zero.1 h1) (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hd)
  | succ n ih =>
    by_cases hbn : b.natDegree ≤ n
    · exact ih b hbn φ h
    by_cases hd : (tot k B φ).natDegree = 0
    · exact ⟨0, by rw [map_zero, sub_zero]; exact mem_range_of_natDegree_tot k hd⟩
    have hbe : b.natDegree = n + 1 := by lia
    have hβ : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h0 ↦ by simp [h0] at hbe
    obtain ⟨h1, h2⟩ := tot_defect hC hX (n + 1) b hb
    rw [← h, hsum] at h1 h2
    have h3 := natDegree_sum_lt (k := k) p γ (tot k B φ) m le_rfl hd
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_pow, mul_comm]),
      natDegree_pow, mul_comm] at h1
    have h4 := natDegree_sum_lt (k := k) p γ (tot k B φ) m h1 hd
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt h4, add_zero, ← hbe] at h2
    obtain ⟨β, f, hβf, hf⟩ := exists_root_lead p ε hβ (by lia) m (tot k B φ).natDegree _ h2.symm
      (by
        rcases h1.eq_or_lt with h5 | h5
        · refine Or.inl ⟨hbe.trans h5.symm, (tot k B φ).leadingCoeff, ?_⟩
          rw [hbe, ← h5, mul_comm, coeff_pow_mul_natDegree]
        · refine Or.inr ⟨hbe ▸ h5, hd, coeff_eq_zero_of_natDegree_lt ?_⟩
          rwa [natDegree_pow, mul_comm, hbe])
    set g : B[X] := C β * X ^ f with hg
    have hf0 : f ≠ 0 := by rintro rfl; lia
    have hgq : g ^ p ^ m = C b.leadingCoeff * X ^ b.natDegree := by
      rw [hg, mul_pow, ← C_pow, hβf, ← pow_mul, hf]
    have hgd : g.natDegree ≤ f := natDegree_C_mul_X_pow_le _ _
    have h6 : (b - (g ^ p ^ m + ∑ i ∈ Finset.range m, γ i • g ^ p ^ i)).natDegree ≤ n := by
      rw [hgq, ← sub_sub, self_sub_C_mul_X_pow]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (eraseLead_natDegree_le b).trans (by lia)
      · by_cases hg0 : g.natDegree = 0
        · refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_smul_le _ _).trans ?_
          rw [natDegree_pow_le.trans (by rw [hg0, mul_zero]) |> Nat.le_zero.1]
          exact Nat.zero_le _
        · refine Nat.le_of_lt_succ (natDegree_sum_lt (k := k) p γ g m ?_ hg0)
          rw [Nat.succ_eq_add_one, ← hbe, hf]
          exact Nat.mul_le_mul_right _ hgd
    obtain ⟨g', hg'⟩ := ih _ h6 (φ - defect Δ g) (by
      have : Nontrivial (B[X] ⊗[k] B[X]) := (tot k B).toRingHom.domain_nontrivial
      have : CharP (B[X] ⊗[k] B[X]) p :=
        charP_of_injective_algebraMap (algebraMap k _).injective p
      have h7 (i : ℕ) : (φ - defect Δ g) ^ p ^ i = φ ^ p ^ i - defect Δ (g ^ p ^ i) := by
        rw [sub_pow_char_pow, defect_pow]
      simp_rw [h7, smul_sub]
      rw [Finset.sum_sub_distrib, map_sub, map_add, map_sum, ← h]
      simp_rw [map_smul]
      ring)
    exact ⟨g + g', by rwa [map_add, ← sub_sub]⟩

/-- **The additive elements**: the elements of `B[X]` with defect of additivity in `B ⊗ B` are the
sums of an element of `B` and of an additive polynomial in `X`. -/
theorem mem_additive_of_defect_mem (ε : B →ₐ[k] k)
    (hC : ∀ x, Δ (C x) = incl k B (δ x)) (hX : Δ X = X ⊗ₜ 1 + 1 ⊗ₜ X + incl k B s) (n : ℕ)
    (b : B[X]) (hb : b.natDegree ≤ n) (h : defect Δ b ∈ (incl k B).range) :
    b ∈ LinearMap.range (CAlgHom : B →ₐ[k] B[X]).toLinearMap ⊔
      Submodule.span k (Set.range fun i : ℕ ↦ (X : B[X]) ^ p ^ i) := by
  induction n generalizing b with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hb]
    exact Submodule.mem_sup_left ⟨_, rfl⟩
  | succ n ih =>
    by_cases hbn : b.natDegree ≤ n
    · exact ih b hbn h
    have hbe : b.natDegree = n + 1 := by lia
    have hβ : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h0 ↦ by simp [h0] at hbe
    obtain ⟨σ, hσ⟩ := h
    have h2 := (tot_defect hC hX (n + 1) b hb).2
    have hσ' : incl k B σ = defect Δ b := hσ
    rw [← hσ', tot_incl, coeff_C_of_ne_zero n.succ_ne_zero, ← hbe] at h2
    obtain ⟨⟨c, hc⟩, r, hr⟩ := lead_eq_zero p ε hβ (by lia) h2.symm
    have h3 : b = b.eraseLead + c • X ^ p ^ r := by
      conv_lhs => rw [← eraseLead_add_C_mul_X_pow b, hc, hr]
      rw [Algebra.smul_def]; rfl
    have h4 : defect Δ (X : B[X]) = incl k B s := by
      rw [defect_apply, hX]; ring
    rw [h3]
    refine Submodule.add_mem _ (ih _ ((eraseLead_natDegree_le b).trans (by lia)) ?_)
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩)))
    refine ⟨σ - c • s ^ p ^ r, ?_⟩
    change incl k B _ = _
    rw [map_sub, map_smul, map_pow, hσ', ← h4, ← defect_pow, ← map_smul, ← map_sub]
    congr 1
    exact sub_eq_of_eq_add h3

end Leading

end LeanPool.UnipotentGroups
