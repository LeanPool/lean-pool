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

public import LeanPool.SumOfSquares.Toolkit.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Newton's inequalities

For real variables `x = (xᵢ)_{i ∈ ι}`, `n = |ι|`, let `e_k` be the elementary symmetric
polynomials (`MvPolynomial.esymm`) and `E_k = e_k / binom(n, k)` their means.

* **Newton's inequalities** (`SoS.Derives.newton`): `E_k² ≥ E_{k-1} E_{k+1}` for `k ≥ 1`, from no
  hypotheses, in degree `2k` and size `2`.
* **Products** (`SoS.Newton.esymm_mul_esymm`), shared with Maclaurin's inequalities: with
  `x_S = ∏_{i ∈ S} xᵢ`, `e_m e_{l+1} = ∑_{|S| = m+1, |T| = l} ((m + 1 - |S ∩ T|)/(l + 1 - |S ∩ T|))
  x_S x_T` for `m ≤ l`, and `‖E_j‖₁ ≤ 1` (`SoS.Newton.coeffNorm1_C_inv_mul_esymm_le`).

**Proof.** For `0 ≤ j ≤ k` and `|I| = j`, let `H_I = x_I e_{k-j}(x_{I^c}) = ∑_{|S| = k, S ⊇ I} x_S`
and `F_I = H_I - (binom(k, j)/binom(n, j)) e_k`. For `k < n`,
`E_k² - E_{k-1} E_{k+1} = λ ∑_{j=1}^k binom(k, j)⁻¹ ∑_{|I| = j} F_I²`,
`λ = (n - k + 1)/(k (n - k) binom(n, k)²)`. Both sides are quadratic forms
`∑_{|S| = |T| = k} K(|S ∩ T|) x_S x_T`: counting the `I ⊆ S ∩ T`, `∑_{|I| = j} F_I²` has kernel
`binom(|S ∩ T|, j) - binom(k, j)²/binom(n, j)`; writing `x_U x_V` (`|U| = k - 1`, `|V| = k + 1`)
as the average over `v ∈ V \ U` of `x_{U + v} x_{V - v}`, `e_{k-1} e_{k+1}` has kernel
`(k - |S ∩ T|)/(k + 1 - |S ∩ T|)`; and the kernels agree by
`∑_{j ≤ r} binom(r, j)/binom(m, j) = (m + 1)/(m - r + 1)` (`r ≤ m`). For `k ≥ n`, `E_{k+1} = 0`.

## References

* [R. F. Muirhead, *Some methods applicable to identities and inequalities of symmetric algebraic
  functions of n letters*][Mui03]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Newton

/-- `∑_{j ≤ r} binom(r, j)/binom(m, j) = (m + 1)/(m + 1 - r)` for `r ≤ m`. -/
private theorem sum_choose_div_choose {r m : ℕ} (h : r ≤ m) :
    ∑ j ∈ range (r + 1), (r.choose j : ℝ) / m.choose j = (m + 1) / (m + 1 - r) := by
  induction r generalizing m with
  | zero =>
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    simp [this]
  | succ r ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hterm : ∀ j ∈ range (r + 1), ((r + 1).choose (j + 1) : ℝ) / (m + 1).choose (j + 1) =
        (r + 1) / (m + 1) * ((r.choose j : ℝ) / m.choose j) := fun j hj ↦ by
      have hj : j ≤ m := by rw [mem_range] at hj; omega
      have hm : (m.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
      have h₁ : ((r + 1).choose (j + 1) : ℝ) = (r + 1) * r.choose j / (j + 1) := by
        rw [eq_div_iff (by positivity)]
        exact_mod_cast (Nat.add_one_mul_choose_eq r j).symm
      have h₂ : ((m + 1).choose (j + 1) : ℝ) = (m + 1) * m.choose j / (j + 1) := by
        rw [eq_div_iff (by positivity)]
        exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
      rw [h₁, h₂]
      field_simp
    rw [sum_range_succ', sum_congr rfl hterm, ← mul_sum, ih (by omega)]
    have hr : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
    have h₁ : (m : ℝ) + 1 - r ≠ 0 := by linarith
    have h₂ : (m : ℝ) + 1 + 1 - (r + 1) ≠ 0 := by linarith
    push_cast
    simp only [Nat.choose_zero_right, Nat.cast_one, div_one]
    field_simp
    ring

/-- `∑_{j < N} binom(r, j)/binom(m, j) = (m + 1)/(m + 1 - r)` for `r ≤ m` and `r < N`. -/
private theorem sum_range_choose_div_choose {r m N : ℕ} (h : r ≤ m) (hN : r < N) :
    ∑ j ∈ range N, (r.choose j : ℝ) / m.choose j = (m + 1) / (m + 1 - r) := by
  rw [← sum_choose_div_choose h]
  refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj ↦ ?_).symm
  rw [mem_range, not_lt] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `∑_{|S| = |T| = k} K(S, T) x_S x_T` in the squarefree monomials
`x_S = ∏_{i ∈ S} xᵢ` of degree `k`. -/
private noncomputable def gram (k : ℕ) (K : Finset ι → Finset ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ S ∈ powersetCard k univ, ∑ T ∈ powersetCard k univ,
    C (K S T) * ((∏ i ∈ S, X i) * ∏ i ∈ T, X i)

private theorem gram_congr {k : ℕ} {K K' : Finset ι → Finset ι → ℝ}
    (h : ∀ S ∈ powersetCard k univ, ∀ T ∈ powersetCard k univ, K S T = K' S T) :
    gram k K = gram k K' :=
  sum_congr rfl fun S hS ↦ sum_congr rfl fun T hT ↦ by rw [h S hS T hT]

private theorem sum_gram {α : Type*} (s : Finset α) (k : ℕ) (K : α → Finset ι → Finset ι → ℝ) :
    ∑ a ∈ s, gram k (K a) = gram k fun S T ↦ ∑ a ∈ s, K a S T := by
  unfold gram
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [map_sum, sum_mul]

private theorem C_mul_gram (c : ℝ) (k : ℕ) (K : Finset ι → Finset ι → ℝ) :
    C c * gram k K = gram k fun S T ↦ c * K S T := by
  simp only [gram, mul_sum, map_mul, mul_assoc]

private theorem gram_sub (k : ℕ) (K K' : Finset ι → Finset ι → ℝ) :
    gram k K - gram k K' = gram k fun S T ↦ K S T - K' S T := by
  simp only [gram, ← sum_sub_distrib, map_sub, sub_mul]

/-- `(∑_{|S| = k} w(S) x_S)² = ∑_{|S| = |T| = k} w(S) w(T) x_S x_T`. -/
private theorem sq_sum_C_mul (k : ℕ) (w : Finset ι → ℝ) :
    (∑ S ∈ powersetCard k univ, C (w S) * ∏ i ∈ S, X i) ^ 2 = gram k fun S T ↦ w S * w T := by
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
  rw [map_mul]
  ring

private theorem sq_C_mul_esymm (a : ℝ) (k : ℕ) :
    (C a * esymm ι ℝ k) ^ 2 = gram k fun _ _ ↦ a * a := by
  rw [esymm, mul_sum]
  exact sq_sum_C_mul k fun _ ↦ a

/-- **Moving one element**: `(U, V, v) ↦ (U + v, V - v, v)` maps the triples with `|U| = m`,
`|V| = l + 1`, `v ∈ V \ U` bijectively to the triples with `|S| = m + 1`, `|T| = l`,
`v ∈ S \ T`. -/
private theorem sum_move [DecidableEq ι] {M : Type*} [AddCommMonoid M] (m l : ℕ)
    (Φ : Finset ι → Finset ι → M) :
    ∑ U ∈ powersetCard m univ, ∑ V ∈ powersetCard (l + 1) univ, ∑ _v ∈ V \ U, Φ U V =
      ∑ S ∈ powersetCard (m + 1) univ, ∑ T ∈ powersetCard l univ, ∑ v ∈ S \ T,
        Φ (S.erase v) (insert v T) := by
  rw [← sum_product', ← sum_product', sum_sigma', sum_sigma']
  refine sum_nbij' (fun y ↦ ⟨(insert y.2 y.1.1, y.1.2.erase y.2), y.2⟩)
    (fun y ↦ ⟨(y.1.1.erase y.2, insert y.2 y.1.2), y.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨U, V⟩, v⟩ h
    simp only [mem_sigma, mem_product, mem_powersetCard, subset_univ, true_and, mem_sdiff] at h ⊢
    obtain ⟨⟨hU, hV⟩, hvV, hvU⟩ := h
  · rw [card_insert_of_notMem hvU, card_erase_of_mem hvV, hU, hV]
    exact ⟨⟨rfl, rfl⟩, mem_insert_self v U, notMem_erase v V⟩
  · rw [card_insert_of_notMem hvU, card_erase_of_mem hvV, hU, hV]
    exact ⟨⟨rfl, rfl⟩, mem_insert_self v V, notMem_erase v U⟩
  · rw [erase_insert hvU, insert_erase hvV]
  · rw [erase_insert hvU, insert_erase hvV]
  · rw [erase_insert hvU, insert_erase hvV]

/-- `e_m e_{l+1} = ∑_{|S| = m+1, |T| = l} ((m + 1 - |S ∩ T|)/(l + 1 - |S ∩ T|)) x_S x_T` for
`m ≤ l`, with `x_S = ∏_{i ∈ S} xᵢ`: write `x_U x_V` as the average over `v ∈ V \ U` of
`x_{U + v} x_{V - v}`. -/
theorem esymm_mul_esymm [DecidableEq ι] {m l : ℕ} (hml : m ≤ l) :
    esymm ι ℝ m * esymm ι ℝ (l + 1) =
      ∑ S ∈ powersetCard (m + 1) univ, ∑ T ∈ powersetCard l univ,
        C (((m : ℝ) + 1 - #(S ∩ T)) / (l + 1 - #(S ∩ T))) * ((∏ i ∈ S, X i) * ∏ i ∈ T, X i) := by
  let Φ : Finset ι → Finset ι → MvPolynomial ι ℝ := fun U V ↦
    C (1 / ((l : ℝ) + 1 - #(U ∩ V))) * ((∏ i ∈ U, X i) * ∏ i ∈ V, X i)
  have h₁ : esymm ι ℝ m * esymm ι ℝ (l + 1) = ∑ U ∈ powersetCard m univ,
      ∑ V ∈ powersetCard (l + 1) univ, ∑ _v ∈ V \ U, Φ U V := by
    rw [esymm, esymm, sum_mul_sum]
    refine sum_congr rfl fun U hU ↦ sum_congr rfl fun V hV ↦ ?_
    rw [mem_powersetCard] at hU hV
    have hle : #(U ∩ V) ≤ m := (card_le_card inter_subset_left).trans hU.2.le
    have hle' : (#(U ∩ V) : ℝ) ≤ m := by exact_mod_cast hle
    have hml' : (m : ℝ) ≤ l := by exact_mod_cast hml
    have hc : (#(V \ U) : ℝ) = l + 1 - #(U ∩ V) := by
      rw [card_sdiff, hV.2, Nat.cast_sub (by omega)]
      push_cast
      ring
    simp only [Φ]
    rw [sum_const_C_mul, hc, mul_one_div_cancel (by linarith), map_one, one_mul]
  have h₂ : ∀ S ∈ powersetCard (m + 1) univ, ∀ T ∈ powersetCard l univ, ∀ v ∈ S \ T,
      Φ (S.erase v) (insert v T) = Φ S T := fun S _ T _ v hv ↦ by
    rw [mem_sdiff] at hv
    have hST : S.erase v ∩ insert v T = S ∩ T := by
      rw [inter_insert_of_notMem (notMem_erase v S), erase_inter,
        erase_eq_of_notMem fun h ↦ hv.2 (mem_inter.1 h).2]
    simp only [Φ]
    rw [hST, prod_insert hv.2, ← prod_erase_mul S _ hv.1]
    ring
  rw [h₁, sum_move]
  refine sum_congr rfl fun S hS ↦ sum_congr rfl fun T hT ↦ ?_
  rw [sum_congr rfl (h₂ S hS T hT)]
  rw [mem_powersetCard] at hS hT
  have hle : #(S ∩ T) ≤ m + 1 := (card_le_card inter_subset_left).trans hS.2.le
  have hc : (#(S \ T) : ℝ) = m + 1 - #(S ∩ T) := by
    rw [card_sdiff, hS.2, inter_comm, Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [Φ]
  rw [sum_const_C_mul, hc, mul_one_div]

/-- `e_m e_{m+2} = ∑_{|S| = |T| = m+1} (m + 1 - |S ∩ T|)/(m + 2 - |S ∩ T|) x_S x_T`. -/
private theorem esymm_mul_esymm_add_two [DecidableEq ι] (m : ℕ) :
    esymm ι ℝ m * esymm ι ℝ (m + 2) =
      gram (m + 1) fun S T ↦ ((m : ℝ) + 1 - #(S ∩ T)) / (m + 2 - #(S ∩ T)) := by
  rw [esymm_mul_esymm (l := m + 1) (Nat.le_succ m), gram]
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
  push_cast
  ring_nf

/-- The `j`-subsets of `ι` contained in `A` are the `j`-subsets of `A`. -/
private theorem filter_subset_powersetCard [DecidableEq ι] (j : ℕ) (A : Finset ι) :
    {I ∈ powersetCard j (univ : Finset ι) | I ⊆ A} = powersetCard j A := by
  ext I
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  tauto

private theorem sum_ite_subset [DecidableEq ι] (j : ℕ) (A : Finset ι) :
    ∑ I ∈ powersetCard j univ, (if I ⊆ A then (1 : ℝ) else 0) = (#A).choose j := by
  rw [sum_boole, filter_subset_powersetCard, card_powersetCard]

/-- The coefficient `[I ⊆ S] - binom(k, j)/binom(n, j)` of `x_S` in `F_I`, `|I| = j`. -/
private noncomputable def weight [DecidableEq ι] (k j : ℕ) (I S : Finset ι) : ℝ :=
  (if I ⊆ S then 1 else 0) - (k.choose j : ℝ) / (Fintype.card ι).choose j

/-- The kernel of `∑_{|I| = j} F_I²` is `binom(|S ∩ T|, j) - binom(k, j)²/binom(n, j)`. -/
private theorem sum_weight_mul_weight [DecidableEq ι] {k j : ℕ} {S T : Finset ι}
    (hS : #S = k) (hT : #T = k) (hj : j ≤ Fintype.card ι) :
    ∑ I ∈ powersetCard j univ, weight k j I S * weight k j I T =
      (#(S ∩ T)).choose j - (k.choose j : ℝ) ^ 2 / (Fintype.card ι).choose j := by
  have h : ∀ I : Finset ι, (if I ⊆ S then (1 : ℝ) else 0) * (if I ⊆ T then 1 else 0) =
      if I ⊆ S ∩ T then 1 else 0 := fun I ↦ by
    by_cases hIS : I ⊆ S <;> by_cases hIT : I ⊆ T <;> simp [hIS, hIT, subset_inter_iff]
  have hn : ((Fintype.card ι).choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  simp only [weight, sub_mul, mul_sub, sum_sub_distrib, h, ← sum_mul, ← mul_sum, sum_ite_subset,
    sum_const, card_powersetCard, card_univ, hS, hT, nsmul_eq_mul]
  field_simp
  ring

/-- `∑_{|I| = j} F_I² = ∑_{|S| = |T| = k} (∑_{|I| = j} w_I(S) w_I(T)) x_S x_T`. -/
private theorem sum_sq_layer [DecidableEq ι] (k j : ℕ) :
    ∑ I ∈ powersetCard j (univ : Finset ι),
        (∑ S ∈ powersetCard k univ, C (weight k j I S) * ∏ i ∈ S, X i) ^ 2 =
      gram k fun S T ↦ ∑ I ∈ powersetCard j univ, weight k j I S * weight k j I T := by
  simp only [sq_sum_C_mul]
  exact sum_gram _ _ _

/-- `λ = (n - k + 1)/(k (n - k) binom(n, k)²)` for `k = m + 1`. -/
private noncomputable def lam (n m : ℕ) : ℝ :=
  ((n : ℝ) - m) / ((m + 1) * (n - m - 1) * (n.choose (m + 1) : ℝ) ^ 2)

private theorem lam_nonneg {n m : ℕ} (hm : m + 2 ≤ n) : 0 ≤ lam n m := by
  have : (m : ℝ) + 2 ≤ n := by exact_mod_cast hm
  exact div_nonneg (by linarith) (mul_nonneg (mul_nonneg (by positivity) (by linarith))
    (sq_nonneg _))

/-- The kernel of `E_k² - E_{k-1} E_{k+1}` at `|S ∩ T| = t`, `k = m + 1`, in terms of `λ`. -/
private theorem newton_kernel {n m : ℕ} {t : ℝ} (hm : m + 2 ≤ n) (ht : t ≤ m + 1) :
    (n.choose (m + 1) : ℝ)⁻¹ * (n.choose (m + 1) : ℝ)⁻¹ -
        (n.choose m : ℝ)⁻¹ * (n.choose (m + 2) : ℝ)⁻¹ * ((m + 1 - t) / (m + 2 - t)) =
      lam n m * ((m + 1 + 1) / (m + 1 + 1 - t) - (n + 1) / (n + 1 - (m + 1))) := by
  have hn : (m : ℝ) + 2 ≤ n := by exact_mod_cast hm
  have hv : (n.choose (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h₁ : (n.choose m : ℝ) = n.choose (m + 1) * (m + 1) / (n - m) := by
    rw [eq_div_iff (by linarith)]
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n m)
    push_cast [Nat.cast_sub (by omega : m ≤ n)] at this
    exact this.symm
  have h₂ : (n.choose (m + 2) : ℝ) = n.choose (m + 1) * (n - m - 1) / (m + 2) := by
    rw [eq_div_iff (by positivity)]
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n (m + 1))
    push_cast [Nat.cast_sub (by omega : m + 1 ≤ n)] at this
    linear_combination this
  have d₁ : (n : ℝ) - m ≠ 0 := by linarith
  have d₂ : (n : ℝ) - m - 1 ≠ 0 := by linarith
  have d₃ : (m : ℝ) + 2 - t ≠ 0 := by linarith
  rw [h₁, h₂, lam, show (m : ℝ) + 1 + 1 = m + 2 by ring, show (n : ℝ) + 1 - (m + 1) = n - m by ring]
  field_simp
  ring

omit [Fintype ι] in
private theorem C_mul_mul_C_mul (b c : ℝ) (p q : MvPolynomial ι ℝ) :
    C b * p * (C c * q) = C (b * c) * (p * q) := by
  rw [map_mul]
  ring

/-- **The certificate**: `E_k² - E_{k-1} E_{k+1} = ∑_{j ≤ k} (λ / binom(k, j)) ∑_{|I| = j} F_I²`
for `k = m + 1 < n`. -/
private theorem newton_eq [DecidableEq ι] {m : ℕ} (hm : m + 2 ≤ Fintype.card ι) :
    (C ((Fintype.card ι).choose (m + 1) : ℝ)⁻¹ * esymm ι ℝ (m + 1)) ^ 2 -
        C ((Fintype.card ι).choose m : ℝ)⁻¹ * esymm ι ℝ m *
          (C ((Fintype.card ι).choose (m + 2) : ℝ)⁻¹ * esymm ι ℝ (m + 2)) =
      ∑ j ∈ range (m + 2), C (lam (Fintype.card ι) m / (m + 1).choose j) *
        ∑ I ∈ powersetCard j univ,
          (∑ S ∈ powersetCard (m + 1) univ, C (weight (m + 1) j I S) * ∏ i ∈ S, X i) ^ 2 := by
  rw [sq_C_mul_esymm, C_mul_mul_C_mul, esymm_mul_esymm_add_two, C_mul_gram, gram_sub]
  simp only [sum_sq_layer, C_mul_gram]
  rw [sum_gram]
  refine gram_congr fun S hS T hT ↦ ?_
  rw [mem_powersetCard] at hS hT
  have hle : #(S ∩ T) ≤ m + 1 := (card_le_card inter_subset_left).trans hS.2.le
  have hj : ∀ j ∈ range (m + 2), lam (Fintype.card ι) m / (m + 1).choose j *
      ∑ I ∈ powersetCard j univ, weight (m + 1) j I S * weight (m + 1) j I T =
      lam (Fintype.card ι) m * ((#(S ∩ T)).choose j / (m + 1).choose j -
        (m + 1).choose j / (Fintype.card ι).choose j) := fun j hj ↦ by
    rw [mem_range] at hj
    rw [sum_weight_mul_weight hS.2 hT.2 (by omega)]
    have h₁ : ((m + 1).choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h₂ : ((Fintype.card ι).choose j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    field_simp
  rw [sum_congr rfl hj, ← mul_sum, sum_sub_distrib,
    sum_range_choose_div_choose (r := #(S ∩ T)) (m := m + 1) hle (by omega),
    sum_range_choose_div_choose (r := m + 1) (m := Fintype.card ι) (by omega) (by omega)]
  push_cast
  exact newton_kernel hm (by exact_mod_cast hle)

/-- The mean `E_j = e_j / binom(n, j)` has `‖E_j‖₁ ≤ 1`. -/
theorem coeffNorm1_C_inv_mul_esymm_le (j : ℕ) :
    coeffNorm1 (C ((Fintype.card ι).choose j : ℝ)⁻¹ * esymm ι ℝ j) ≤ 1 := by
  have h : coeffNorm1 (esymm ι ℝ j) ≤ (Fintype.card ι).choose j := by
    have := coeffNorm1_sum_le_card_mul (powersetCard j (univ : Finset ι))
      (fun S ↦ ∏ i ∈ S, (X i : MvPolynomial ι ℝ)) (b := 1) fun S _ ↦ (coeffNorm1_prod_X S id).le
    rwa [card_powersetCard, card_univ, mul_one] at this
  rw [coeffNorm1_C_mul, abs_inv, Nat.abs_cast]
  rcases eq_or_ne ((Fintype.card ι).choose j : ℝ) 0 with h0 | h0
  · rw [h0, inv_zero, zero_mul]
    exact zero_le_one
  · rwa [inv_mul_le_one₀ (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm)]

end Newton

namespace Derives

variable {ι : Type*} [Fintype ι]

/-- **Newton's inequalities**: `E_k² ≥ E_{k-1} E_{k+1}` for the means `E_k = e_k / binom(n, k)` of
the elementary symmetric polynomials of real variables, `k ≥ 1`, `n = |ι|`, from no hypotheses, in
degree `2k` and size `2`.

Known; SoS proof in [Mui03, note of April 4, 1903]. -/
theorem newton {k : ℕ} (hk : 1 ≤ k) :
    Derives (∅ : System ι) (2 * k) 0 2
      ((C ((Fintype.card ι).choose k : ℝ)⁻¹ * esymm ι ℝ k) ^ 2 -
        C ((Fintype.card ι).choose (k - 1) : ℝ)⁻¹ * esymm ι ℝ (k - 1) *
          (C ((Fintype.card ι).choose (k + 1) : ℝ)⁻¹ * esymm ι ℝ (k + 1))) := by
  classical
  refine of_isSumSq ∅ ?_ ?_ ?_
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 from rfl]
    rcases lt_or_ge (Fintype.card ι) (m + 2) with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, inv_zero, map_zero, zero_mul, mul_zero,
        sub_zero]
      exact IsSumSq.sq _
    · rw [Newton.newton_eq h]
      exact IsSumSq.sum fun j _ ↦ isSumSq_C_mul
        (div_nonneg (Newton.lam_nonneg h) (Nat.cast_nonneg _)) (IsSumSq.sum_sq _ _)
  · have h₁ : ∀ j, (C ((Fintype.card ι).choose j : ℝ)⁻¹ * esymm ι ℝ j).totalDegree ≤ j :=
      fun j ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_esymm_le j)
    refine (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le 2 (h₁ k))
      (totalDegree_mul_le_of_le (h₁ (k - 1)) (h₁ (k + 1)))).trans ?_
    omega
  · have h := coeffNorm1_sub_le_of_le
      (coeffNorm1_pow_le_of_le (Newton.coeffNorm1_C_inv_mul_esymm_le (ι := ι) k) 2)
      (coeffNorm1_mul_le_of_le (Newton.coeffNorm1_C_inv_mul_esymm_le (ι := ι) (k - 1))
        (Newton.coeffNorm1_C_inv_mul_esymm_le (ι := ι) (k + 1)))
    norm_num at h
    exact h

end Derives

end SoS
