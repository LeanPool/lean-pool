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

public import LeanPool.SumOfSquares.Toolkit.Gaussian.Exponential
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Prod

/-!
# Coefficient contractions

Polynomials in `2s` vectors of variables `x_i = (x_{i,c})_{c ∈ ι}` and `y_i = (y_{i,c})_{c ∈ ι}`,
`i ∈ Fin s`, indexed by `((false, i), c)` and `((true, i), c)`. For a finite set `A` of exponents
on `ι` and weights `g_i(α)`, the **contraction** `contr A g F = ∑_{k, l ∈ A^s} g_k g_l [x^k y^l] F`
(with `g_k = ∏_i g_i(k_i)`) reads only monomials of degree `≤ 2sD` when `|α| ≤ D` on `A`
(`contr_eq_zero_of_isHigh`), factorizes on products `F(x) G(y)` as `Φ(F) Φ(G)` with
`Φ(F) = contrX A g F = ∑_{k ∈ A^s} g_k [x^k] F` (`contr_rename_mul`), and is invariant under
the swap `x_i ↔ y_i` of one pair of vectors (`contr_rename_swapVar`).
-/

@[expose] public section

namespace SoS.Gaussian.Certificate

open MvPolynomial Finset Function

variable {ι : Type*} {s : ℕ}

section Exponents

/-- The variable `x_{i,c}`. -/
def ex (w : Fin s × ι) : (Bool × Fin s) × ι := ((false, w.1), w.2)

/-- The variable `y_{i,c}`. -/
def ey (w : Fin s × ι) : (Bool × Fin s) × ι := ((true, w.1), w.2)

theorem ex_injective : Injective (ex : Fin s × ι → _) := fun _ _ h ↦ by
  simp only [ex, Prod.mk.injEq, true_and] at h
  exact Prod.ext h.1 h.2

theorem ey_injective : Injective (ey : Fin s × ι → _) := fun _ _ h ↦ by
  simp only [ey, Prod.mk.injEq, true_and] at h
  exact Prod.ext h.1 h.2

theorem ex_notMem_range_ey (w : Fin s × ι) : ex w ∉ Set.range ey := by
  rintro ⟨w', h⟩
  simp [ex, ey] at h

theorem ey_notMem_range_ex (w : Fin s × ι) : ey w ∉ Set.range ex := by
  rintro ⟨w', h⟩
  simp [ex, ey] at h

private theorem mapDomain_add_inj {a b a' b' : Fin s × ι →₀ ℕ}
    (h : a.mapDomain ex + b.mapDomain ey = a'.mapDomain ex + b'.mapDomain ey) :
    a = a' ∧ b = b' := by
  constructor <;> ext w
  · simpa [Finsupp.mapDomain_apply_of_injective ex_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (ex_notMem_range_ey _)] using
      DFunLike.congr_fun h (ex w)
  · simpa [Finsupp.mapDomain_apply_of_injective ey_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (ey_notMem_range_ex _)] using
      DFunLike.congr_fun h (ey w)

variable [Fintype ι]

/-- The exponent of `x^k = ∏_{i,c} x_{i,c}^{k_i(c)}`. -/
noncomputable def expX (k : Fin s → ι →₀ ℕ) : Fin s × ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun w ↦ k w.1 w.2

/-- The family `(k_i)_i, (l_i)_i` indexed by `Bool × Fin s`. -/
def pairExp (k l : Fin s → ι →₀ ℕ) (j : Bool × Fin s) : ι →₀ ℕ := cond j.1 (l j.2) (k j.2)

/-- The exponent of `x^k y^l`. -/
noncomputable def expXY (k l : Fin s → ι →₀ ℕ) : (Bool × Fin s) × ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun jc ↦ pairExp k l jc.1 jc.2

@[simp]
theorem expX_apply (k : Fin s → ι →₀ ℕ) (w : Fin s × ι) : expX k w = k w.1 w.2 := rfl

@[simp]
theorem expXY_apply (k l : Fin s → ι →₀ ℕ) (v : (Bool × Fin s) × ι) :
    expXY k l v = pairExp k l v.1 v.2 := rfl

theorem expXY_eq (k l : Fin s → ι →₀ ℕ) :
    expXY k l = (expX k).mapDomain ex + (expX l).mapDomain ey := by
  ext ⟨⟨b, i⟩, c⟩
  cases b
  · rw [Finsupp.add_apply, show ((false, i), c) = ex (i, c) from rfl,
      Finsupp.mapDomain_apply_of_injective ex_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (ex_notMem_range_ey _)]
    rfl
  · rw [Finsupp.add_apply, show ((true, i), c) = ey (i, c) from rfl,
      Finsupp.mapDomain_apply_of_injective ey_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (ey_notMem_range_ex _), zero_add]
    rfl

theorem degree_expX (k : Fin s → ι →₀ ℕ) : (expX k).degree = ∑ i, (k i).degree := by
  simp [Finsupp.degree_eq_sum, Fintype.sum_prod_type]

theorem degree_expXY (k l : Fin s → ι →₀ ℕ) :
    (expXY k l).degree = ∑ i, (k i).degree + ∑ i, (l i).degree := by
  rw [expXY_eq, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain, degree_expX,
    degree_expX]

/-- The coefficient of `x^k y^l` in `F(x) G(y)` is `[x^k] F · [y^l] G`. -/
theorem coeff_expXY_rename_mul {K : Type*} [CommSemiring K] (k l : Fin s → ι →₀ ℕ)
    (F G : MvPolynomial (Fin s × ι) K) :
    (rename ex F * rename ey G).coeff (expXY k l) = F.coeff (expX k) * G.coeff (expX l) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add F F' hF hF' =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hF, hF']
  | monomial a r =>
    induction G using MvPolynomial.induction_on' with
    | add G G' hG hG' =>
      simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hG, hG']
    | monomial b r' =>
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, coeff_monomial, coeff_monomial,
        coeff_monomial, expXY_eq]
      by_cases ha : a = expX k
      · by_cases hb : b = expX l
        · simp [ha, hb]
        · rw [ite_eq_right fun h ↦ hb (mapDomain_add_inj h).2, ite_eq_right hb, mul_zero]
      · rw [ite_eq_right fun h ↦ ha (mapDomain_add_inj h).1, ite_eq_right ha, zero_mul]

end Exponents

section Contraction

variable [Fintype ι] {K : Type*} [CommRing K] (A : Finset (ι →₀ ℕ))
  (g : Fin s → (ι →₀ ℕ) → K)

/-- The weight `g_k = ∏_i g_i(k_i)`. -/
def weight (k : Fin s → ι →₀ ℕ) : K := ∏ i, g i (k i)

/-- The contraction `Φ(F) = ∑_{k ∈ A^s} g_k [x^k] F` of a polynomial in one vector family. -/
noncomputable def contrX : MvPolynomial (Fin s × ι) K →ₗ[K] K :=
  ∑ k ∈ Fintype.piFinset fun _ ↦ A, weight g k • lcoeff K (expX k)

/-- The contraction `T(F) = ∑_{k, l ∈ A^s} g_k g_l [x^k y^l] F`. -/
noncomputable def contr : MvPolynomial ((Bool × Fin s) × ι) K →ₗ[K] K :=
  ∑ k ∈ Fintype.piFinset fun _ ↦ A, ∑ l ∈ Fintype.piFinset fun _ ↦ A,
    (weight g k * weight g l) • lcoeff K (expXY k l)

theorem contrX_apply (F : MvPolynomial (Fin s × ι) K) :
    contrX A g F = ∑ k ∈ Fintype.piFinset fun _ ↦ A, weight g k * F.coeff (expX k) := by
  simp [contrX]

theorem contr_apply (F : MvPolynomial ((Bool × Fin s) × ι) K) :
    contr A g F = ∑ k ∈ Fintype.piFinset fun _ ↦ A, ∑ l ∈ Fintype.piFinset fun _ ↦ A,
      weight g k * weight g l * F.coeff (expXY k l) := by
  simp [contr]

/-- **Factorization**: `T(F(x) G(y)) = Φ(F) Φ(G)`. -/
theorem contr_rename_mul (F G : MvPolynomial (Fin s × ι) K) :
    contr A g (rename ex F * rename ey G) = contrX A g F * contrX A g G := by
  rw [contr_apply, contrX_apply, contrX_apply, sum_mul_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [coeff_expXY_rename_mul]
  ring

theorem contr_bilin {J : Type*} (t : Finset J) (b : J → K) (u : J → MvPolynomial (Fin s × ι) K) :
    contr A g (bilin ex ey t b u) = ∑ j ∈ t, b j * contrX A g (u j) ^ 2 := by
  simp only [bilin, map_sum, C_mul', map_smul, contr_rename_mul, smul_eq_mul, sq]

omit [Fintype ι] [CommRing K] in
theorem sum_degree_le {D : ℕ} (hA : ∀ α ∈ A, α.degree ≤ D) {k : Fin s → ι →₀ ℕ}
    (hk : k ∈ Fintype.piFinset fun _ ↦ A) : ∑ i, (k i).degree ≤ s * D := by
  simpa using sum_le_sum fun i (_ : i ∈ univ) ↦ hA _ (Fintype.mem_piFinset.1 hk i)

/-- The contraction reads only monomials of degree `≤ 2sD`. -/
theorem contr_eq_zero_of_isHigh {D : ℕ} (hA : ∀ α ∈ A, α.degree ≤ D)
    {F : MvPolynomial ((Bool × Fin s) × ι) K} (hF : IsHigh (2 * (s * D) + 1) F) :
    contr A g F = 0 := by
  rw [contr_apply]
  refine sum_eq_zero fun k hk ↦ sum_eq_zero fun l hl ↦ ?_
  rw [hF _ ?_, mul_zero]
  have := sum_degree_le A hA hk
  have := sum_degree_le A hA hl
  rw [degree_expXY]
  omega

/-- Contractions commute with coefficient maps. -/
theorem contr_map {K' : Type*} [CommRing K'] (f : K →+* K')
    (F : MvPolynomial ((Bool × Fin s) × ι) K) :
    contr A (fun i α ↦ f (g i α)) (map f F) = f (contr A g F) := by
  simp [contr_apply, weight, coeff_map, map_sum, map_mul, map_prod]

end Contraction

section Swap

variable (A : Finset (ι →₀ ℕ)) {K : Type*} [CommRing K] (g : Fin s → (ι →₀ ℕ) → K)

/-- The swap `x_i ↔ y_i` of the `i`-th pair of vectors. -/
def swapVar (i : Fin s) : (Bool × Fin s) × ι ≃ (Bool × Fin s) × ι :=
  (Equiv.swap (false, i) (true, i)).prodCongr (Equiv.refl ι)

theorem swapVar_symm (i : Fin s) : (swapVar (ι := ι) i).symm = swapVar i := by
  simp [swapVar, Equiv.prodCongr_symm]

private theorem weight_update (k : Fin s → ι →₀ ℕ) (i : Fin s) (v : ι →₀ ℕ) :
    weight g (update k i v) = g i v * ∏ x ∈ univ \ {i}, g x (k x) := by
  rw [weight]
  simp_rw [apply_update (fun j ↦ g j) k i v]
  exact prod_update_of_mem (mem_univ i) _ _

theorem swapVar_ex (i : Fin s) (w : Fin s × ι) :
    swapVar i (ex w) = if w.1 = i then ey w else ex w := by
  rcases w with ⟨j, c⟩
  by_cases h : j = i
  · subst h
    simp [swapVar, ex, ey]
  · simp [swapVar, ex, h, Equiv.swap_apply_of_ne_of_ne]

theorem swapVar_ey (i : Fin s) (w : Fin s × ι) :
    swapVar i (ey w) = if w.1 = i then ex w else ey w := by
  rcases w with ⟨j, c⟩
  by_cases h : j = i
  · subst h
    simp [swapVar, ex, ey]
  · simp [swapVar, ey, h, Equiv.swap_apply_of_ne_of_ne]

variable [Fintype ι]

private theorem expXY_swap (k l : Fin s → ι →₀ ℕ) (i : Fin s) :
    expXY k l = (expXY (update k i (l i)) (update l i (k i))).mapDomain (swapVar i) := by
  ext ⟨⟨b, j⟩, c⟩
  rw [Finsupp.mapDomain_equiv_apply, swapVar_symm]
  by_cases hj : j = i
  · subst hj
    cases b <;> simp [swapVar, pairExp]
  · cases b <;> simp [swapVar, pairExp, Equiv.swap_apply_of_ne_of_ne, hj]

/-- **Swap invariance**: `T(F ∘ (x_i ↔ y_i)) = T(F)`. -/
theorem contr_rename_swapVar (i : Fin s) (F : MvPolynomial ((Bool × Fin s) × ι) K) :
    contr A g (rename (swapVar i) F) = contr A g F := by
  classical
  rw [contr_apply, contr_apply, ← sum_product', ← sum_product']
  let sw : (Fin s → ι →₀ ℕ) × (Fin s → ι →₀ ℕ) → (Fin s → ι →₀ ℕ) × (Fin s → ι →₀ ℕ) :=
    fun x ↦ (update x.1 i (x.2 i), update x.2 i (x.1 i))
  have hsw : ∀ x, sw (sw x) = x := fun x ↦ by simp [sw]
  have hmem : ∀ x ∈ (Fintype.piFinset fun _ ↦ A) ×ˢ (Fintype.piFinset fun _ ↦ A),
      sw x ∈ (Fintype.piFinset fun _ ↦ A) ×ˢ (Fintype.piFinset fun _ ↦ A) := by
    intro x hx
    simp only [mem_product, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hj : j = i <;> simp [sw, hj, hx.1, hx.2]
  refine sum_nbij' sw sw hmem hmem (fun x _ ↦ hsw x) (fun x _ ↦ hsw x) fun x _ ↦ ?_
  rw [expXY_swap x.1 x.2 i, coeff_rename_mapDomain _ (swapVar i).injective]
  simp only [sw, weight_update]
  rw [weight, weight, prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i),
    prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i) fun j ↦ g j (x.2 j)]
  ring

end Swap

end SoS.Gaussian.Certificate
