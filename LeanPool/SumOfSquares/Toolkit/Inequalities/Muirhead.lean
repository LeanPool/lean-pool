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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.NonnegativeCoefficients
public import Mathlib.Data.Fintype.Perm

/-!
# Muirhead's inequality

For an exponent vector `γ : ι → ℕ` over `n = |ι|` variables, let `[γ] = ∑_σ x^{γ ∘ σ}`, the sum
of the monomials `x^{γ ∘ σ} = ∏ᵢ xᵢ^{γ (σ i)}` over the permutations `σ` of `ι`. A vector `α`
*majorizes* `β` (`SoS.Majorizes α β`) when `∑ᵢ αᵢ = ∑ᵢ βᵢ` and `∑ᵢ (βᵢ - c)₊ ≤ ∑ᵢ (αᵢ - c)₊` for
every `c ∈ ℕ`.

* **Muirhead's inequality** (`SoS.Derives.muirhead`): if `α` majorizes `β`, then
  `{xᵢ ≥ 0} ⊢ [β] ≤ [α]`, in degree `d = ∑ᵢ αᵢ`, with at most `min(n, d - 2)` hypotheses in each
  term of the proof, and size `n! (∑ᵢ αᵢ² - ∑ᵢ βᵢ²)`.
* **A transfer** (`SoS.Derives.muirhead_transfer`): for `αₖ ≥ αₗ + 2`, with `α'` equal to `α`
  except `α'ₖ = αₖ - 1` and `α'ₗ = αₗ + 1`, `{xᵢ ≥ 0} ⊢ [α'] ≤ [α]`, in degree `d`, with at most
  `min(n, d - 2)` hypotheses in each term of the proof, and size `2 n! (αₖ - αₗ - 1)`.

**Proof.** For a transfer, `[α] = [α ∘ τ]` for the transposition `τ` of `k` and `l`, and with
`a = αₗ`, `m = αₖ - αₗ ≥ 2`, and `R = ∏_{i ≠ k, l} xᵢ^{αᵢ}`,

  `x^α + x^{α ∘ τ} - x^{α'} - x^{α' ∘ τ} = (xₖ - xₗ)² (xₖ xₗ)^a R ∑_{j < m - 1} xₖʲ xₗ^{m-2-j}`,

so `2 ([α] - [α'])` is the sum over `σ` of this identity with the variables permuted by `σ`, each
term a squared difference times a polynomial with nonnegative coefficients
(`SoS.Derives.sq_sub_mul_of_coeff_nonneg`). By
induction on `∑ᵢ αᵢ²`, which drops by `2 (αₖ - αₗ - 1)` at a transfer, majorization gives a chain
of transfers, and their sizes add up to `n! (∑ᵢ αᵢ² - ∑ᵢ βᵢ²)`. With `S_c(γ) = ∑ᵢ (γᵢ - c)₊`: if
`S_c(β) = S_c(α)` for every `c`, then `β` is a permutation of `α` and `[α] = [β]`. Otherwise
`S_c(β) < S_c(α)` on a maximal interval `b < c < a`. Since `c ↦ S_c(β)` is convex, and `S_c(α)` is
linear between consecutive entries of `α`, `a` and `b` are entries of `α`, and the transfer from
an entry `a` to an entry `b` lowers `S_c(α)` by one on that interval and keeps it elsewhere.

## References

* [R. F. Muirhead, *Some methods applicable to identities and inequalities of symmetric algebraic
  functions of n letters*][Mui03]
* [P. E. Frenkel and P. Horváth, *Minkowski's inequality and sums of squares*][FH14]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Equiv

open scoped Nat

variable {ι : Type*} [Fintype ι]

/-- **Majorization**: `α` majorizes `β` when `∑ᵢ αᵢ = ∑ᵢ βᵢ` and `∑ᵢ (βᵢ - c)₊ ≤ ∑ᵢ (αᵢ - c)₊` for
every threshold `c ∈ ℕ` (truncated subtraction). For the entries sorted in decreasing order, this
is equivalent to `α₁ + ⋯ + αⱼ ≥ β₁ + ⋯ + βⱼ` for every `j`, with equality for `j = |ι|`. -/
def Majorizes (α β : ι → ℕ) : Prop :=
  ∑ i, α i = ∑ i, β i ∧ ∀ c : ℕ, ∑ i, (β i - c) ≤ ∑ i, (α i - c)

namespace Muirhead

variable [DecidableEq ι]

/-! ### A transfer -/

/-- The sum `∑_σ σ f` of a polynomial over the permutations `σ` of the variables. -/
private noncomputable def orbitSum (f : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ σ : Perm ι, rename σ f

private theorem orbitSum_rename (τ : Perm ι) (f : MvPolynomial ι ℝ) :
    orbitSum (rename τ f) = orbitSum f := by
  simp only [orbitSum, rename_rename, ← Perm.coe_mul]
  exact Equiv.sum_comp (Equiv.mulRight τ) fun σ : Perm ι ↦ rename σ f

/-- Pairing `σ` with `σ τ`: `∑_σ σ (A + τ A - B - τ B) = 2 (∑_σ σ A - ∑_σ σ B)`. -/
private theorem sum_rename_add_rename_sub (τ : Perm ι) (A B : MvPolynomial ι ℝ) :
    ∑ σ : Perm ι, rename σ (A + rename τ A - B - rename τ B) = 2 * (orbitSum A - orbitSum B) := by
  have h := orbitSum_rename τ A
  have h' := orbitSum_rename τ B
  simp only [orbitSum] at h h' ⊢
  simp only [map_add, map_sub, sum_add_distrib, sum_sub_distrib, h, h']
  ring

private theorem orbitSum_prod_X_pow (γ : ι → ℕ) :
    orbitSum (∏ i, X i ^ γ i) = ∑ σ : Perm ι, ∏ i, (X i : MvPolynomial ι ℝ) ^ γ (σ i) := by
  refine (Equiv.sum_comp (Equiv.inv (Perm ι)) _).symm.trans (sum_congr rfl fun σ _ ↦ ?_)
  simp only [Equiv.inv_apply, map_prod, map_pow, rename_X]
  rw [← Equiv.prod_comp σ]
  simp

/-- `∏ᵢ fᵢ = fₖ fₗ ∏_{i ≠ k, l} fᵢ`. -/
private theorem prod_eq_mul_mul_prod {M : Type*} [CommMonoid M] {k l : ι} (hkl : k ≠ l)
    (f : ι → M) : ∏ i, f i = f k * f l * ∏ i ∈ (univ.erase k).erase l, f i := by
  rw [mul_assoc, mul_prod_erase _ _ (mem_erase.2 ⟨hkl.symm, mem_univ l⟩),
    mul_prod_erase _ _ (mem_univ k)]

/-- `∑ᵢ fᵢ = fₖ + fₗ + ∑_{i ≠ k, l} fᵢ`. -/
private theorem sum_eq_add_add_sum {M : Type*} [AddCommMonoid M] {k l : ι} (hkl : k ≠ l)
    (f : ι → M) : ∑ i, f i = f k + f l + ∑ i ∈ (univ.erase k).erase l, f i := by
  rw [add_assoc, add_sum_erase _ _ (mem_erase.2 ⟨hkl.symm, mem_univ l⟩),
    add_sum_erase _ _ (mem_univ k)]

/-- The transferred vector agrees with `α` outside `k` and `l`. -/
private theorem update_update_eq {α : ι → ℕ} {k l : ι} (u v : ℕ) {i : ι}
    (hi : i ∈ (univ.erase k).erase l) : Function.update (Function.update α k u) l v i = α i := by
  obtain ⟨hil, hi⟩ := mem_erase.1 hi
  rw [Function.update_of_ne hil, Function.update_of_ne (mem_erase.1 hi).1]

/-- A sum of `g` over the transferred vector: `∑ᵢ g(α'ᵢ) + g(αₖ) + g(αₗ) = ∑ᵢ g(αᵢ) + g(u) + g(v)`
for `α'` equal to `α` except `α'ₖ = u` and `α'ₗ = v`. -/
private theorem sum_update_update {M : Type*} [AddCommMonoid M] (g : ℕ → M) (α : ι → ℕ) {k l : ι}
    (hkl : k ≠ l) (u v : ℕ) :
    ∑ i, g (Function.update (Function.update α k u) l v i) + (g (α k) + g (α l)) =
      ∑ i, g (α i) + (g u + g v) := by
  rw [sum_eq_add_add_sum hkl, sum_eq_add_add_sum hkl (fun i ↦ g (α i)),
    sum_congr rfl fun i hi ↦ congrArg g (update_update_eq u v hi), Function.update_self,
    Function.update_of_ne hkl, Function.update_self]
  abel

/-- The monomial of a vector `γ` equal to `α` outside `k` and `l`, and its transposition. -/
private theorem prod_X_pow_eq {α γ : ι → ℕ} {k l : ι} (hkl : k ≠ l)
    (hγ : ∀ i ∈ (univ.erase k).erase l, γ i = α i) :
    (∏ i, X i ^ γ i : MvPolynomial ι ℝ) =
        X k ^ γ k * X l ^ γ l * ∏ i ∈ (univ.erase k).erase l, X i ^ α i ∧
      rename (swap k l) (∏ i, X i ^ γ i : MvPolynomial ι ℝ) =
        X l ^ γ k * X k ^ γ l * ∏ i ∈ (univ.erase k).erase l, X i ^ α i := by
  have hR : ∏ i ∈ (univ.erase k).erase l, (X i : MvPolynomial ι ℝ) ^ γ i =
      ∏ i ∈ (univ.erase k).erase l, X i ^ α i := prod_congr rfl fun i hi ↦ by rw [hγ i hi]
  refine ⟨by rw [prod_eq_mul_mul_prod hkl, hR], ?_⟩
  simp only [map_prod, map_pow, rename_X]
  rw [prod_eq_mul_mul_prod hkl, swap_apply_left, swap_apply_right, ← hR]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  obtain ⟨hil, hi⟩ := mem_erase.1 hi
  rw [swap_apply_of_ne_of_ne (mem_erase.1 hi).1 hil]

/-- The factor `G = R (xₖ xₗ)^{αₗ} ∑_{j ≤ c} xₖʲ xₗ^{c-j}`, `R = ∏_{i ≠ k, l} xᵢ^{αᵢ}`, of the
transfer identity. -/
private noncomputable def factor (α : ι → ℕ) (k l : ι) (c : ℕ) : MvPolynomial ι ℝ :=
  (∏ i ∈ (univ.erase k).erase l, X i ^ α i) * (X k * X l) ^ α l *
    ∑ j ∈ range (c + 1), X k ^ j * X l ^ (c + 1 - 1 - j)

/-- **The transfer identity**: for `αₖ = αₗ + c + 2` and `τ` the transposition of `k` and `l`,
`x^α + τ x^α - x^{α'} - τ x^{α'} = (xₖ - xₗ)² G`. -/
private theorem transfer_eq {α : ι → ℕ} {k l : ι} (hkl : k ≠ l) {c : ℕ}
    (hc : α k = α l + c + 2) :
    (∏ i, X i ^ α i : MvPolynomial ι ℝ) + rename (swap k l) (∏ i, X i ^ α i) -
        ∏ i, X i ^ Function.update (Function.update α k (α k - 1)) l (α l + 1) i -
        rename (swap k l)
          (∏ i, X i ^ Function.update (Function.update α k (α k - 1)) l (α l + 1) i) =
      (X k - X l) ^ 2 * factor α k l c := by
  have hk' : Function.update (Function.update α k (α k - 1)) l (α l + 1) k = α l + c + 1 := by
    rw [Function.update_of_ne hkl, Function.update_self]
    omega
  have hl' : Function.update (Function.update α k (α k - 1)) l (α l + 1) l = α l + 1 :=
    Function.update_self _ _ _
  obtain ⟨h₁, h₂⟩ := prod_X_pow_eq (α := α) (γ := α) hkl fun _ _ ↦ rfl
  obtain ⟨h₃, h₄⟩ := prod_X_pow_eq (α := α)
    (γ := Function.update (Function.update α k (α k - 1)) l (α l + 1)) hkl
    fun i hi ↦ update_update_eq _ _ hi
  have hgeom := geom_sum₂_mul (X k : MvPolynomial ι ℝ) (X l) (c + 1)
  rw [h₂, h₁, h₄, h₃, hk', hl', hc, factor]
  linear_combination (-(X k - X l) * (∏ i ∈ (univ.erase k).erase l, X i ^ α i) *
    (X k * X l) ^ α l) * hgeom

/-- The polynomial `G` of the transfer identity has nonnegative coefficients, degree at most
`∑ᵢ αᵢ - 2`, and `‖G‖₁ ≤ c + 1`. -/
private theorem transfer_factor {α : ι → ℕ} {k l : ι} (hkl : k ≠ l) {c : ℕ}
    (hc : α k = α l + c + 2) :
    (∀ m, 0 ≤ (factor α k l c).coeff m) ∧ (factor α k l c).totalDegree ≤ ∑ i, α i - 2 ∧
      coeffNorm1 (factor α k l c) ≤ c + 1 := by
  unfold factor
  have hX : ∀ i, ∀ m, 0 ≤ (X i : MvPolynomial ι ℝ).coeff m := coeff_X_nonneg
  refine ⟨coeff_mul_nonneg (coeff_mul_nonneg
      (coeff_prod_nonneg _ fun i _ ↦ coeff_pow_nonneg (hX i) _)
      (coeff_pow_nonneg (coeff_mul_nonneg (hX k) (hX l)) _))
      (coeff_sum_nonneg _ fun j _ ↦ coeff_mul_nonneg (coeff_pow_nonneg (hX k) _)
        (coeff_pow_nonneg (hX l) _)), ?_, ?_⟩
  · have hR : (∏ i ∈ (univ.erase k).erase l, (X i : MvPolynomial ι ℝ) ^ α i).totalDegree ≤
        ∑ i ∈ (univ.erase k).erase l, α i :=
      (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ ↦ (totalDegree_X_pow i _).le)
    have hB := totalDegree_pow_le_of_le (α l) (totalDegree_mul_le_of_le
      (totalDegree_X (R := ℝ) k).le (totalDegree_X (R := ℝ) l).le)
    have hS : (∑ j ∈ range (c + 1), (X k : MvPolynomial ι ℝ) ^ j *
        X l ^ (c + 1 - 1 - j)).totalDegree ≤ c :=
      totalDegree_finsetSum_le fun j hj ↦ (totalDegree_mul_le_of_le
        (totalDegree_X_pow k j).le (totalDegree_X_pow l _).le).trans (by
          rw [mem_range] at hj
          omega)
    have hsum := sum_eq_add_add_sum hkl α
    have := totalDegree_mul_le_of_le (totalDegree_mul_le_of_le hR hB) hS
    omega
  · have hR : coeffNorm1 (∏ i ∈ (univ.erase k).erase l, (X i : MvPolynomial ι ℝ) ^ α i) ≤ 1 :=
      (coeffNorm1_prod_le _ _).trans (by simp)
    have hB : coeffNorm1 (((X k : MvPolynomial ι ℝ) * X l) ^ α l) ≤ 1 :=
      (coeffNorm1_pow_le_of_le (coeffNorm1_mul_le_of_le (coeffNorm1_X k).le
        (coeffNorm1_X l).le) _).trans (by simp)
    have hS := coeffNorm1_sum_le_card_mul (range (c + 1))
      (fun j ↦ (X k : MvPolynomial ι ℝ) ^ j * X l ^ (c + 1 - 1 - j)) (b := 1) fun j _ ↦
        (coeffNorm1_mul_le_of_le (coeffNorm1_X_pow k j).le (coeffNorm1_X_pow l _).le).trans
          (by simp)
    have := coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le hR hB) hS
    simpa using this

end Muirhead

namespace Derives

variable [DecidableEq ι]

/-- **A transfer**: `[α'] ≤ [α]` for `[γ] = ∑_σ x^{γ ∘ σ}`, `αₖ ≥ αₗ + 2`, and `α'` equal to `α`
except `α'ₖ = αₖ - 1` and `α'ₗ = αₗ + 1`: from the hypotheses `xᵢ ≥ 0`, in degree `d = ∑ᵢ αᵢ`,
with at most `min(n, d - 2)` hypotheses in each term of the proof, and size `2 n! (αₖ - αₗ - 1)`,
`n = |ι|`.

Known; for one transfer, SoS proof in [Mui03, §1]. -/
theorem muirhead_transfer {α : ι → ℕ} {k l : ι} (h : α l + 2 ≤ α k) :
    Derives (System.ineqs (Set.range X)) (∑ i, α i) (min (Fintype.card ι) (∑ i, α i - 2))
      (2 * (Fintype.card ι)! * ((α k : ℝ) - α l - 1))
      (∑ σ : Perm ι, ∏ i, X i ^ α (σ i) - ∑ σ : Perm ι,
        ∏ i, X i ^ Function.update (Function.update α k (α k - 1)) l (α l + 1) (σ i)) := by
  have hkl : k ≠ l := by rintro rfl; omega
  obtain ⟨c, hc⟩ : ∃ c, α k = α l + c + 2 := ⟨α k - α l - 2, by omega⟩
  obtain ⟨hG, hGd, hGn⟩ := Muirhead.transfer_factor hkl hc
  have hd : 2 ≤ ∑ i, α i := (by omega : 2 ≤ α k).trans
    (single_le_sum (fun i _ ↦ Nat.zero_le (α i)) (mem_univ k))
  have hterm : ∀ σ ∈ (univ : Finset (Perm ι)), Derives (System.ineqs (Set.range X)) (∑ i, α i)
      (min (Fintype.card ι) (∑ i, α i - 2)) (2 * (c + 1))
      (C (1 / 2 : ℝ) * rename σ ((X k - X l) ^ 2 * Muirhead.factor α k l c)) := fun σ _ ↦ by
    have h := (sq_sub_mul_of_coeff_nonneg (σ k) (σ l) (coeff_rename_nonneg σ hG)
      ((totalDegree_rename_le σ _).trans hGd)).C_mul (c := 1 / 2) (by norm_num)
    rw [Nat.sub_add_cancel hd] at h
    refine (h.mono_size ?_).congr (by simp only [map_mul, map_pow, map_sub, rename_X])
    have := (coeffNorm1_rename_le σ _).trans hGn
    linarith
  refine ((sum univ hterm).mono_size (le_of_eq ?_)).congr ?_
  · rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul, hc]
    push_cast
    ring
  · have hC : (C (1 / 2 : ℝ) : MvPolynomial ι ℝ) * 2 = 1 := by
      rw [← map_ofNat C 2, ← C_mul]
      norm_num
    rw [← mul_sum, ← Muirhead.transfer_eq hkl hc, Muirhead.sum_rename_add_rename_sub,
      Muirhead.orbitSum_prod_X_pow, Muirhead.orbitSum_prod_X_pow]
    linear_combination (∑ σ : Perm ι, ∏ i, (X i : MvPolynomial ι ℝ) ^ α (σ i) -
      ∑ σ : Perm ι, ∏ i, (X i : MvPolynomial ι ℝ) ^
        Function.update (Function.update α k (α k - 1)) l (α l + 1) (σ i)) * hC

end Derives

namespace Muirhead

/-! ### Majorization gives a chain of transfers -/

/-- `S_c(γ) = S_{c+1}(γ) + #{i | c < γᵢ}` for `S_c(γ) = ∑ᵢ (γᵢ - c)₊`. -/
private theorem sum_sub_eq_add_card (γ : ι → ℕ) (c : ℕ) :
    ∑ i, (γ i - c) = ∑ i, (γ i - (c + 1)) + (univ.filter (c < γ ·)).card := by
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> omega

/-- If no entry of `α` is `c + 1` and `S_{c+1}(α) ≤ S_{c+1}(β)`, then
`S_c(α) + S_{c+2}(α) ≤ S_c(β) + S_{c+2}(β)`: `S(α)` is linear on `[c, c + 2]` and `S(β)` is
convex. -/
private theorem sum_sub_add_le {α β : ι → ℕ} {c : ℕ} (h : ∀ i, α i ≠ c + 1)
    (h₁ : ∑ i, (α i - (c + 1)) ≤ ∑ i, (β i - (c + 1))) :
    ∑ i, (α i - c) + ∑ i, (α i - (c + 2)) ≤ ∑ i, (β i - c) + ∑ i, (β i - (c + 2)) := by
  have hα : ∑ i, (α i - c) + ∑ i, (α i - (c + 2)) = 2 * ∑ i, (α i - (c + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by have := h i; omega
  have hβ : 2 * ∑ i, (β i - (c + 1)) ≤ ∑ i, (β i - c) + ∑ i, (β i - (c + 2)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ by omega
  omega

/-- If no entry of `α` is `0` and `S_0(α) ≤ S_0(β)`, then `S_1(α) ≤ S_1(β)`. -/
private theorem sum_sub_one_le {α β : ι → ℕ} (h : ∀ i, α i ≠ 0)
    (h₀ : ∑ i, (α i - 0) ≤ ∑ i, (β i - 0)) : ∑ i, (α i - 1) ≤ ∑ i, (β i - 1) := by
  have hα := sum_sub_eq_add_card α 0
  have hβ := sum_sub_eq_add_card β 0
  rw [zero_add] at hα hβ
  have hc : (univ.filter (0 < α ·)).card = (univ.filter (0 < β ·)).card +
      (univ.filter fun i ↦ ¬0 < β i).card := by
    rw [card_filter_add_card_filter_not, filter_true_of_mem fun i _ ↦ Nat.pos_of_ne_zero (h i)]
  omega

/-- If `S_c(α) = S_c(β)` for every `c`, then `β` is a permutation of `α`: the entries of each value
have the same number. -/
private theorem exists_perm {α β : ι → ℕ} (h : ∀ c, ∑ i, (α i - c) = ∑ i, (β i - c)) :
    ∃ π : Perm ι, ∀ i, β (π i) = α i := by
  have hgt : ∀ c, (univ.filter (c < α ·)).card = (univ.filter (c < β ·)).card := fun c ↦ by
    have := sum_sub_eq_add_card α c
    have := sum_sub_eq_add_card β c
    have := h c
    have := h (c + 1)
    omega
  have hsplit : ∀ (γ : ι → ℕ) (v : ℕ), (univ.filter (v ≤ γ ·)).card =
      (univ.filter (γ · = v)).card + (univ.filter (v < γ ·)).card := fun γ v ↦ by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega
  have hcard : ∀ v, Fintype.card {i // α i = v} = Fintype.card {i // β i = v} := fun v ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hge : (univ.filter (v ≤ α ·)).card = (univ.filter (v ≤ β ·)).card := by
      rcases v with _ | v
      · simp
      · simpa only [Nat.succ_le_iff] using hgt v
    have := hsplit α v
    have := hsplit β v
    have := hgt v
    omega
  exact ⟨Equiv.ofFiberEquiv fun v ↦ Fintype.equivOfCardEq (hcard v),
    fun i ↦ Equiv.ofFiberEquiv_map _ i⟩

variable [DecidableEq ι]

/-- If `α` majorizes `β` and `S_c(β) < S_c(α)` for some `c`, then a transfer from an entry `a` of
`α` to an entry `b ≤ a - 2` keeps majorizing `β`: `b < c < a` for a maximal interval of
thresholds where `S_c(β) < S_c(α)`. -/
private theorem exists_transfer {α β : ι → ℕ} (h : Majorizes α β) {c₀ : ℕ}
    (hc₀ : ∑ i, (β i - c₀) < ∑ i, (α i - c₀)) :
    ∃ k l, α l + 2 ≤ α k ∧
      Majorizes (Function.update (Function.update α k (α k - 1)) l (α l + 1)) β := by
  have h0 : ∑ i, (α i - 0) = ∑ i, (β i - 0) := by simpa using h.1
  -- The upper end `a` of the interval, an entry of `α`.
  have hex : ∃ c, c₀ ≤ c ∧ ∑ i, (α i - c) ≤ ∑ i, (β i - c) := by
    refine ⟨∑ i, α i + c₀, by omega, le_of_eq_of_le (sum_eq_zero fun i _ ↦ ?_) (Nat.zero_le _)⟩
    have := single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (mem_univ i)
    omega
  have ha := Nat.find_spec hex
  have hlt : ∀ c, c₀ ≤ c → c < Nat.find hex → ∑ i, (β i - c) < ∑ i, (α i - c) :=
    fun c h₁ h₂ ↦ by
      have := Nat.find_min hex h₂
      push Not at this
      exact this h₁
  have ha₀ : c₀ < Nat.find hex := lt_of_le_of_ne ha.1 fun e ↦ by rw [← e] at ha; omega
  obtain ⟨k, hk⟩ : ∃ k, α k = Nat.find hex := by
    by_contra hno
    push Not at hno
    obtain ⟨a, ha'⟩ : ∃ a, Nat.find hex = a + 1 := ⟨Nat.find hex - 1, by omega⟩
    have := sum_sub_add_le (c := a) (by rwa [← ha']) (ha' ▸ ha.2)
    have := h.2 (a + 2)
    have := hlt a (by omega) (by omega)
    omega
  -- The lower end `b` of the interval, an entry of `α`.
  have hb : ∑ i, (α i - Nat.findGreatest (fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) c₀) ≤
      ∑ i, (β i - Nat.findGreatest (fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) c₀) :=
    Nat.findGreatest_spec (P := fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) (m := 0)
      (Nat.zero_le _) h0.le
  have hgt : ∀ c, Nat.findGreatest (fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) c₀ < c →
      c ≤ c₀ → ∑ i, (β i - c) < ∑ i, (α i - c) := fun c h₁ h₂ ↦
    not_le.1 (Nat.findGreatest_is_greatest (P := fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) h₁ h₂)
  set b := Nat.findGreatest (fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) c₀
  have hb₀ : b < c₀ := lt_of_le_of_ne (Nat.findGreatest_le c₀) fun e ↦ by rw [e] at hb; omega
  obtain ⟨l, hl⟩ : ∃ l, α l = b := by
    by_contra hno
    push Not at hno
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · have := sum_sub_one_le (by rwa [← hb0]) h0.le
      have := hgt 1 (by omega) (by omega)
      omega
    · obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have := sum_sub_add_le (c := b') (by rwa [← hb']) (hb' ▸ hb)
      have := h.2 b'
      have := hgt (b' + 2) (by omega) (by omega)
      omega
  -- The transfer from `k` to `l`.
  have hkl : k ≠ l := by rintro rfl; omega
  refine ⟨k, l, by omega, ?_, fun c ↦ ?_⟩
  · have e := sum_update_update id α hkl (α k - 1) (α l + 1)
    simp only [id] at e
    rw [← h.1]
    omega
  · have e := sum_update_update (· - c) α hkl (α k - 1) (α l + 1)
    have h₁ := h.2 c
    have h₂ : b < c → c < Nat.find hex → ∑ i, (β i - c) < ∑ i, (α i - c) := fun h₃ h₄ ↦
      (le_or_gt c c₀).elim (hgt c h₃) fun h₅ ↦ hlt c h₅.le h₄
    omega

/-- Muirhead's inequality by strong induction on `∑ᵢ αᵢ²`. -/
private theorem muirhead_of_sum_sq {β : ι → ℕ} (N : ℕ) : ∀ α : ι → ℕ, ∑ i, α i ^ 2 = N →
    Majorizes α β →
    Derives (System.ineqs (Set.range X)) (∑ i, α i) (min (Fintype.card ι) (∑ i, α i - 2))
      ((Fintype.card ι)! * (∑ i, (α i : ℝ) ^ 2 - ∑ i, (β i : ℝ) ^ 2))
      (∑ σ : Perm ι, ∏ i, X i ^ α (σ i) - ∑ σ : Perm ι, ∏ i, X i ^ β (σ i)) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro α hN h
  by_cases hall : ∀ c, ∑ i, (α i - c) = ∑ i, (β i - c)
  · -- `β` is a permutation of `α`.
    obtain ⟨π, hπ⟩ := exists_perm hall
    have e : ∑ σ : Perm ι, ∏ i, (X i : MvPolynomial ι ℝ) ^ α (σ i) =
        ∑ σ : Perm ι, ∏ i, X i ^ β (σ i) := by
      simp only [← hπ]
      exact Equiv.sum_comp (Equiv.mulLeft π) fun σ ↦ ∏ i, (X i : MvPolynomial ι ℝ) ^ β (σ i)
    have e' : ∑ i, (α i : ℝ) ^ 2 = ∑ i, (β i : ℝ) ^ 2 := by
      simp only [← hπ]
      exact Equiv.sum_comp π fun i ↦ (β i : ℝ) ^ 2
    exact (Derives.zero _ _ _ (by rw [e', sub_self, mul_zero])).congr (by rw [e, sub_self])
  -- A transfer, then induction.
  push Not at hall
  obtain ⟨c₀, hc₀⟩ := hall
  obtain ⟨k, l, hkl, hα'⟩ := exists_transfer h (lt_of_le_of_ne (h.2 c₀) (Ne.symm hc₀))
  have hk : k ≠ l := by rintro rfl; omega
  have hsq := sum_update_update (· ^ 2) α hk (α k - 1) (α l + 1)
  have hsq' := sum_update_update (fun x : ℕ ↦ (x : ℝ) ^ 2) α hk (α k - 1) (α l + 1)
  set α' := Function.update (Function.update α k (α k - 1)) l (α l + 1)
  have hsum : ∑ i, α' i = ∑ i, α i := hα'.1.trans h.1.symm
  have hlt : ∑ i, α' i ^ 2 < N := by
    obtain ⟨d, hd⟩ : ∃ d, α k = α l + 2 + d := ⟨α k - α l - 2, by omega⟩
    have : (α k - 1) ^ 2 + (α l + 1) ^ 2 + 2 ≤ α k ^ 2 + α l ^ 2 := by
      rw [hd, show α l + 2 + d - 1 = α l + 1 + d by omega]
      nlinarith
    omega
  have h₁ := ih _ hlt α' rfl hα'
  rw [hsum] at h₁
  refine ((Derives.muirhead_transfer hkl).add h₁ |>.mono_size (le_of_eq ?_)).congr (by ring)
  rw [Nat.cast_sub (by omega : 1 ≤ α k)] at hsq'
  push_cast at hsq'
  linear_combination ((Fintype.card ι)! : ℝ) * hsq'

end Muirhead

namespace Derives

variable [DecidableEq ι]

/-- **Muirhead's inequality** `[β] ≤ [α]` for `[γ] = ∑_σ x^{γ ∘ σ}`, the sum over the permutations
`σ` of `ι`, when `α` majorizes `β`: from the hypotheses `xᵢ ≥ 0`, in degree `d = ∑ᵢ αᵢ`, with at
most `min(n, d - 2)` hypotheses in each term of the proof, and size `n! (∑ᵢ αᵢ² - ∑ᵢ βᵢ²)`,
`n = |ι|`.

Known; SoS proof in [Mui03, §1], by a chain of transfers, and in [FH14, Lemma 2]. -/
theorem muirhead {α β : ι → ℕ} (h : Majorizes α β) :
    Derives (System.ineqs (Set.range X)) (∑ i, α i) (min (Fintype.card ι) (∑ i, α i - 2))
      ((Fintype.card ι)! * (∑ i, (α i : ℝ) ^ 2 - ∑ i, (β i : ℝ) ^ 2))
      (∑ σ : Perm ι, ∏ i, X i ^ α (σ i) - ∑ σ : Perm ι, ∏ i, X i ^ β (σ i)) :=
  Muirhead.muirhead_of_sum_sq _ α rfl h

end Derives

end SoS
