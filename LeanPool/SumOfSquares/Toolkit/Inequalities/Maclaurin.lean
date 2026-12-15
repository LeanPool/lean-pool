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

public import LeanPool.SumOfSquares.Toolkit.Inequalities.Muirhead
public import LeanPool.SumOfSquares.Toolkit.Inequalities.Newton
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Maclaurin's inequalities

For `n = |ι|` variables `xᵢ = X i`, let `e_k` be the elementary symmetric polynomials
(`MvPolynomial.esymm`) and `E_k = e_k / binom(n, k)` their means, so `E_0 = 1` and `E_k = 0` for
`k > n`.

* **Maclaurin's inequalities** (`SoS.Derives.maclaurin`): for `r ≤ q ≤ p`,
  `{xᵢ ≥ 0} ⊢ E_p^{q-r} E_r^{p-q} ≤ E_q^{p-r}`, in degree `d = q (p - r)`, with at most
  `min(n, d - 2)` hypotheses in each term of the proof, and size `(p - q) (q - r) (p - r)`. For
  `r = 0` it is
  `E_p^q ≤ E_q^p`, that is `E_p^{1/p} ≤ E_q^{1/q}`, and for `r = q - 1`, `p = q + 1` Newton's
  inequality, which needs no hypotheses (`SoS.Derives.newton`).
* **Newton's inequalities with a gap** (`SoS.Derives.newton_of_nonneg`): for `1 ≤ i ≤ k`,
  `{xᵢ ≥ 0} ⊢ E_{i-1} E_{k+1} ≤ E_i E_k`, in degree `i + k`, with at most `min(n, i + k - 2)`
  hypotheses in each term of the proof, and size `2 (k - i + 1)`.

**Proof.** For `k < n`, with `x_S = ∏_{j ∈ S} xⱼ`, `t = |S ∩ T|`, and
`λ = (k - i + 1)/(2 i (n - k) binom(n, i) binom(n, k))`,

  `E_i E_k - E_{i-1} E_{k+1} =`
    `∑_{|S| = i, |T| = k} ∑_{a ∈ S \ T, b ∈ T \ S} (λ/(k - t)) (xₐ - x_b)² x_{S - a} x_{T - b}`.

Both sides are quadratic forms `∑_{S,T} K(t) x_S x_T`. On the left, `e_{i-1} e_{k+1}` has kernel
`(i - t)/(k + 1 - t)`, by moving one element from the larger set to the smaller one
(`SoS.Newton.esymm_mul_esymm`). On the
right, expanding `(xₐ - x_b)²` and exchanging `b` for `a` in `T`, or `a` for `b` in `S`, gives the
kernel `2 t (n - i - k + t) λ/(k + 1 - t) - 2 (i - t) λ`, and the kernels agree. For `k = n`,
`E_{k+1} = 0` and `E_i E_n = ∑_{|S| = i} x_S² x_{Sᶜ}/binom(n, i)`; for `k > n` both sides vanish.
Maclaurin's inequalities follow from the telescoping identity
(`Finset.pow_mul_pow_sub_pow_eq_sum`), since each `E_j` has nonnegative coefficients.

## References

* [P. E. Frenkel and P. Horváth, *Minkowski's inequality and sums of squares*][FH14]
* [R. Fujisawa, *Algebraic means*][Fuj18]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Maclaurin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Double counting -/

/-- **Exchange**: for a fixed `S`, `(T, a, b) ↦ (T - b + a, a, b)` maps the triples with `|T| = k`,
`a ∈ S \ T`, `b ∈ T \ S` bijectively to the triples with `|T| = k`, `a ∈ S ∩ T`, `b ∉ S ∪ T`. -/
private theorem sum_exchange {M : Type*} [AddCommMonoid M] (S : Finset ι) (k : ℕ)
    (f : Finset ι → ι → ι → M) :
    ∑ T ∈ powersetCard k univ, ∑ a ∈ S \ T, ∑ b ∈ T \ S, f T a b =
      ∑ T ∈ powersetCard k univ, ∑ a ∈ S ∩ T, ∑ b ∈ univ \ (S ∪ T),
        f (insert b (T.erase a)) a b := by
  rw [sum_sigma', sum_sigma', sum_sigma', sum_sigma']
  refine sum_nbij' (fun x ↦ ⟨⟨insert x.1.2 (x.1.1.erase x.2), x.1.2⟩, x.2⟩)
    (fun x ↦ ⟨⟨insert x.2 (x.1.1.erase x.1.2), x.1.2⟩, x.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨T, a⟩, b⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_sdiff, mem_inter,
      mem_union, mem_univ] at h ⊢
  · obtain ⟨⟨hT, haS, haT⟩, hbT, hbS⟩ := h
    have hab : b ≠ a := fun e ↦ hbS (e ▸ haS)
    refine ⟨⟨?_, haS, mem_insert_self _ _⟩, ?_⟩
    · rw [card_insert_of_notMem fun h ↦ haT (mem_of_mem_erase h), card_erase_of_mem hbT, hT]
      have : 0 < k := hT ▸ card_pos.2 ⟨b, hbT⟩
      omega
    · rw [mem_insert, mem_erase]
      tauto
  · obtain ⟨⟨hT, haS, haT⟩, hb⟩ := h
    have hab : a ≠ b := fun e ↦ hb (Or.inl (e ▸ haS))
    refine ⟨⟨?_, haS, ?_⟩, mem_insert_self _ _, fun h ↦ hb (Or.inl h)⟩
    · rw [card_insert_of_notMem fun h ↦ hb (Or.inr (mem_of_mem_erase h)),
        card_erase_of_mem haT, hT]
      have : 0 < k := hT ▸ card_pos.2 ⟨a, haT⟩
      omega
    · rw [mem_insert, mem_erase]
      tauto
  · obtain ⟨⟨-, -, haT⟩, hbT, -⟩ := h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    rw [erase_insert fun h ↦ haT (mem_of_mem_erase h), insert_erase hbT]
  · obtain ⟨⟨-, -, haT⟩, hb⟩ := h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    rw [erase_insert fun h ↦ hb (Or.inr (mem_of_mem_erase h)), insert_erase haT]
  · obtain ⟨⟨-, -, haT⟩, hbT, -⟩ := h
    rw [erase_insert fun h ↦ haT (mem_of_mem_erase h), insert_erase hbT]

omit [Fintype ι] in
/-- `(xₐ - x_b)² x_{S - a} x_{T - b} = x_S x_{T - b + a} + x_{S - a + b} x_T - 2 x_S x_T` for
`a ∈ S \ T` and `b ∈ T \ S`. -/
private theorem sq_sub_mul_prod_erase {S T : Finset ι} {a b : ι} (ha : a ∈ S \ T)
    (hb : b ∈ T \ S) :
    (X a - X b) ^ 2 * ((∏ j ∈ S.erase a, X j) * ∏ j ∈ T.erase b, X j : MvPolynomial ι ℝ) =
      (∏ j ∈ S, X j) * ∏ j ∈ insert a (T.erase b), X j +
        (∏ j ∈ insert b (S.erase a), X j) * ∏ j ∈ T, X j -
          2 * ((∏ j ∈ S, X j) * ∏ j ∈ T, X j) := by
  rw [mem_sdiff] at ha hb
  rw [prod_insert fun h ↦ ha.2 (mem_of_mem_erase h), prod_insert fun h ↦ hb.2 (mem_of_mem_erase h),
    ← mul_prod_erase S (fun j ↦ (X j : MvPolynomial ι ℝ)) ha.1,
    ← mul_prod_erase T (fun j ↦ (X j : MvPolynomial ι ℝ)) hb.1]
  ring

/-- The terms `x_S x_{T - b + a}` of the certificate, by exchange (`Maclaurin.sum_exchange`):
`(T - b + a) ∩ S` has one element more than `T ∩ S`. -/
private theorem sum_exchange_left (S : Finset ι) (k : ℕ) (u : ℕ → ℝ) :
    ∑ T ∈ powersetCard k univ, ∑ a ∈ S \ T, ∑ b ∈ T \ S,
        C (u #(S ∩ T)) * ((∏ j ∈ S, X j) * ∏ j ∈ insert a (T.erase b), X j) =
      ∑ T ∈ powersetCard k univ, C (#(S ∩ T) * (#(univ \ (S ∪ T)) * u (#(S ∩ T) - 1))) *
        ((∏ j ∈ S, X j) * ∏ j ∈ T, X j) := by
  rw [sum_exchange]
  refine sum_congr rfl fun T _ ↦ ?_
  have h : ∀ a ∈ S ∩ T, ∀ b ∈ univ \ (S ∪ T),
      C (u #(S ∩ insert b (T.erase a))) * ((∏ j ∈ S, X j) *
        ∏ j ∈ insert a ((insert b (T.erase a)).erase b), X j) =
      C (u (#(S ∩ T) - 1)) * ((∏ j ∈ S, (X j : MvPolynomial ι ℝ)) * ∏ j ∈ T, X j) := by
    intro a ha b hb
    simp only [mem_sdiff, mem_union, mem_univ, true_and, not_or] at hb
    rw [inter_insert_of_notMem hb.1, inter_erase, card_erase_of_mem ha,
      erase_insert fun h ↦ hb.2 (mem_of_mem_erase h), insert_erase (mem_inter.1 ha).2]
  rw [sum_congr rfl fun a ha ↦ sum_congr rfl (h a ha),
    sum_congr rfl fun _ _ ↦ sum_const_C_mul _ _ _, sum_const_C_mul]

/-- The terms `x_{S - a + b} x_T` of the certificate, by exchange for a fixed `T`. -/
private theorem sum_exchange_right (T : Finset ι) (i : ℕ) (u : ℕ → ℝ) :
    ∑ S ∈ powersetCard i univ, ∑ b ∈ T \ S, ∑ a ∈ S \ T,
        C (u #(S ∩ T)) * ((∏ j ∈ insert b (S.erase a), X j) * ∏ j ∈ T, X j) =
      ∑ S ∈ powersetCard i univ, C (#(S ∩ T) * (#(univ \ (S ∪ T)) * u (#(S ∩ T) - 1))) *
        ((∏ j ∈ S, X j) * ∏ j ∈ T, X j) := by
  rw [sum_exchange T i fun S b a ↦
    C (u #(S ∩ T)) * ((∏ j ∈ insert b (S.erase a), (X j : MvPolynomial ι ℝ)) * ∏ j ∈ T, X j)]
  refine sum_congr rfl fun S _ ↦ ?_
  have h : ∀ b ∈ T ∩ S, ∀ a ∈ univ \ (T ∪ S),
      C (u #(insert a (S.erase b) ∩ T)) * ((∏ j ∈ insert b ((insert a (S.erase b)).erase a),
        X j) * ∏ j ∈ T, X j) =
      C (u (#(S ∩ T) - 1)) * ((∏ j ∈ S, (X j : MvPolynomial ι ℝ)) * ∏ j ∈ T, X j) := by
    intro b hb a ha
    simp only [mem_sdiff, mem_union, mem_univ, true_and, not_or] at ha
    rw [inter_comm] at hb
    rw [insert_inter_of_notMem ha.1, erase_inter, card_erase_of_mem hb,
      erase_insert fun h ↦ ha.2 (mem_of_mem_erase h), insert_erase (mem_inter.1 hb).1]
  rw [sum_congr rfl fun b hb ↦ sum_congr rfl (h b hb),
    sum_congr rfl fun _ _ ↦ sum_const_C_mul _ _ _, sum_const_C_mul, inter_comm T S, union_comm T S]

/-! ### The certificate -/

/-- The scale `λ = (k - i + 1)/(2 i (n - k) binom(n, i) binom(n, k))` of the certificate. -/
private noncomputable def lam (n i k : ℕ) : ℝ :=
  ((k : ℝ) - i + 1) / (2 * i * ((n : ℝ) - k) * n.choose i * n.choose k)

/-- The weight `λ/(k - t)` of the terms with `|S ∩ T| = t`. -/
private noncomputable def wt (n i k t : ℕ) : ℝ := lam n i k / ((k : ℝ) - t)

/-- `t λ/(k - (t - 1)) = t λ/(k + 1 - t)`, also for `t = 0`. -/
private theorem mul_wt_sub_one (n i k t : ℕ) :
    (t : ℝ) * wt n i k (t - 1) = t * (lam n i k / (k + 1 - t)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [wt, Nat.cast_sub ht, Nat.cast_one]
    ring_nf

/-- `(i - t)(k - t) λ/(k - t) = (i - t) λ` for `t ≤ i ≤ k`. -/
private theorem mul_mul_wt {n i k t : ℕ} (hik : i ≤ k) (ht : t ≤ i) :
    ((i : ℝ) - t) * (((k : ℝ) - t) * wt n i k t) = ((i : ℝ) - t) * lam n i k := by
  rcases eq_or_lt_of_le (ht.trans hik) with htk | htk
  · have : i = t := le_antisymm (htk ▸ hik) ht
    simp [this]
  · have : (k : ℝ) - t ≠ 0 := sub_ne_zero.2 (by exact_mod_cast htk.ne')
    rw [wt]
    field_simp

/-- **The kernel identity** at `|S ∩ T| = t`: the coefficient of `x_S x_T` in
`E_i E_k - E_{i-1} E_{k+1}` is `2 t z λ/(k + 1 - t) - 2 (i - t) λ`, `z = n - (i + k - t)`. -/
private theorem kernel_eq {n i k t : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hkn : k < n) (ht : t ≤ i) :
    (n.choose i : ℝ)⁻¹ * (n.choose k : ℝ)⁻¹ -
        (n.choose (i - 1) : ℝ)⁻¹ * (n.choose (k + 1) : ℝ)⁻¹ *
          ((((i - 1 : ℕ) : ℝ) + 1 - t) / ((k : ℝ) + 1 - t)) =
      2 * ((t : ℝ) * (((n : ℝ) - (i + k - t)) * wt n i k (t - 1))) -
        ((i : ℝ) - t) * (((k : ℝ) - t) * (2 * wt n i k t)) := by
  have h₁ : ((t : ℝ) * (((n : ℝ) - (i + k - t)) * wt n i k (t - 1))) =
      (n - (i + k - t)) * (t * (lam n i k / (k + 1 - t))) := by
    rw [← mul_wt_sub_one]
    ring
  have h₂ : ((i : ℝ) - t) * (((k : ℝ) - t) * (2 * wt n i k t)) = 2 * (((i : ℝ) - t) * lam n i k) :=
    by rw [← mul_mul_wt hik ht]; ring
  rw [h₁, h₂, Nat.cast_sub hi, Nat.cast_one, sub_add_cancel]
  have hci := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n (i - 1))
  have hck := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
  rw [Nat.sub_add_cancel hi] at hci
  push_cast [Nat.cast_sub (by omega : i - 1 ≤ n), Nat.cast_sub (by omega : k ≤ n),
    Nat.cast_sub hi] at hci hck
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have ht' : (t : ℝ) ≤ i := by exact_mod_cast ht
  have hA : (n.choose (i - 1) : ℝ) = n.choose i * i / (n - (i - 1)) := by
    rw [eq_div_iff (by linarith)]
    exact hci.symm
  have hB : (n.choose (k + 1) : ℝ) = n.choose k * (n - k) / (k + 1) := by
    rw [eq_div_iff (by linarith)]
    exact hck
  have hni : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hnk : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have d₁ : (k : ℝ) + 1 - t ≠ 0 := by linarith
  have d₂ : (n : ℝ) - k ≠ 0 := by linarith
  have d₃ : (n : ℝ) - (i - 1) ≠ 0 := by linarith
  have d₄ : (i : ℝ) ≠ 0 := by linarith
  have d₅ : (k : ℝ) + 1 ≠ 0 := by linarith
  rw [lam, hA, hB]
  field_simp
  ring

/-- The certificate `∑_{|S| = i, |T| = k} ∑_{a ∈ S \ T, b ∈ T \ S} (λ/(k - |S ∩ T|))
(xₐ - x_b)² x_{S - a} x_{T - b}`. -/
private noncomputable def cert (i k : ℕ) : MvPolynomial ι ℝ :=
  ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ, ∑ a ∈ S \ T, ∑ b ∈ T \ S,
    C (wt (Fintype.card ι) i k #(S ∩ T)) *
      ((X a - X b) ^ 2 * ((∏ j ∈ S.erase a, X j) * ∏ j ∈ T.erase b, X j))

/-- The certificate as a quadratic form in the `x_S x_T`, by exchange. -/
private theorem cert_eq (i k : ℕ) :
    cert (ι := ι) i k = ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ,
      C (2 * (#(S ∩ T) * (#(univ \ (S ∪ T)) * wt (Fintype.card ι) i k (#(S ∩ T) - 1))) -
        #(S \ T) * (#(T \ S) * (2 * wt (Fintype.card ι) i k #(S ∩ T)))) *
          ((∏ j ∈ S, X j) * ∏ j ∈ T, X j) := by
  set u := wt (Fintype.card ι) i k
  have e : cert (ι := ι) i k = ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ,
      ∑ a ∈ S \ T, ∑ b ∈ T \ S,
        (C (u #(S ∩ T)) * ((∏ j ∈ S, X j) * ∏ j ∈ insert a (T.erase b), X j) +
          C (u #(S ∩ T)) * ((∏ j ∈ insert b (S.erase a), X j) * ∏ j ∈ T, X j) -
          C (2 * u #(S ∩ T)) * ((∏ j ∈ S, X j) * ∏ j ∈ T, X j)) :=
    sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ sum_congr rfl fun a ha ↦
      sum_congr rfl fun b hb ↦ by
        rw [sq_sub_mul_prod_erase ha hb, map_mul, map_ofNat]
        ring
  have hB : ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ, ∑ a ∈ S \ T, ∑ b ∈ T \ S,
      C (u #(S ∩ T)) * ((∏ j ∈ insert b (S.erase a), X j) * ∏ j ∈ T, (X j : MvPolynomial ι ℝ)) =
      ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ,
        C (#(S ∩ T) * (#(univ \ (S ∪ T)) * u (#(S ∩ T) - 1))) *
          ((∏ j ∈ S, X j) * ∏ j ∈ T, X j) := by
    rw [sum_comm, sum_congr rfl fun T _ ↦ sum_congr rfl fun S _ ↦ sum_comm,
      sum_congr rfl fun T _ ↦ sum_exchange_right T i u]
    exact sum_comm
  rw [e]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [sum_congr rfl fun S _ ↦ sum_exchange_left S k u, hB]
  simp only [sum_const_C_mul]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [← add_mul, ← sub_mul, ← map_add, ← map_sub]
  congr 2
  ring

omit [Fintype ι] in
/-- `|S \ T| = i - |S ∩ T|` for `|S| = i`. -/
private theorem card_sdiff_eq {S T : Finset ι} {i : ℕ} (hS : #S = i) :
    (#(S \ T) : ℝ) = i - #(S ∩ T) := by
  rw [card_sdiff, inter_comm, hS, Nat.cast_sub (hS ▸ card_le_card inter_subset_left)]

/-- `|(S ∪ T)ᶜ| = n - (i + k - |S ∩ T|)` for `|S| = i`, `|T| = k`. -/
private theorem card_compl_union_eq {S T : Finset ι} {i k : ℕ} (hS : #S = i) (hT : #T = k) :
    (#(univ \ (S ∪ T)) : ℝ) = Fintype.card ι - (i + k - #(S ∩ T)) := by
  have h : (#(S ∪ T) : ℝ) + #(S ∩ T) = i + k := by
    rw [← hS, ← hT]
    exact_mod_cast card_union_add_card_inter S T
  rw [card_univ_sdiff, Nat.cast_sub (card_le_univ _)]
  linarith

/-- **The identity** `E_i E_k - E_{i-1} E_{k+1} = cert` for `1 ≤ i ≤ k < n`: both are quadratic
forms in the `x_S x_T`, with the same kernel (`Maclaurin.kernel_eq`). -/
private theorem esymm_sub_eq_cert {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k)
    (hkn : k < Fintype.card ι) :
    C ((Fintype.card ι).choose i : ℝ)⁻¹ * esymm ι ℝ i *
        (C ((Fintype.card ι).choose k : ℝ)⁻¹ * esymm ι ℝ k) -
      C ((Fintype.card ι).choose (i - 1) : ℝ)⁻¹ * esymm ι ℝ (i - 1) *
        (C ((Fintype.card ι).choose (k + 1) : ℝ)⁻¹ * esymm ι ℝ (k + 1)) = cert i k := by
  have h₁ := Newton.esymm_mul_esymm (ι := ι) (m := i - 1) (l := k) (by omega)
  rw [Nat.sub_add_cancel hi] at h₁
  have h₂ : ∀ (a b : ℝ) (p p' : MvPolynomial ι ℝ), C a * p * (C b * p') = C (a * b) * (p * p') :=
    fun a b p p' ↦ by rw [C_mul]; ring
  rw [h₂, h₂, h₁, esymm, esymm, sum_mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, cert_eq]
  refine sum_congr rfl fun S hS ↦ ?_
  simp only [mul_sum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [mem_powersetCard] at hS hT
  have ht : #(S ∩ T) ≤ i := hS.2 ▸ card_le_card inter_subset_left
  rw [show ∀ (a b c : ℝ) (P : MvPolynomial ι ℝ), C a * P - C b * (C c * P) = C (a - b * c) * P
    from fun a b c P ↦ by rw [map_sub, map_mul]; ring]
  congr 2
  rw [card_sdiff_eq hS.2, card_sdiff_eq (S := T) hT.2, inter_comm T S,
    card_compl_union_eq hS.2 hT.2]
  exact kernel_eq hi hik hkn ht

/-- The certificate is a proof from `xᵢ ≥ 0`: each term is `(xₐ - x_b)²` times a monomial, and
the weights add up to `2 (k - i + 1)/(n - k)`. -/
private theorem derives_cert {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hkn : k < Fintype.card ι) :
    Derives (System.ineqs (Set.range X)) (i + k) (min (Fintype.card ι) (i + k - 2))
      (2 * ((k : ℝ) - i + 1)) (cert (ι := ι) i k) := by
  set n := Fintype.card ι
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hlam : 0 ≤ lam n i k := div_nonneg (by linarith) (by
    have : (0 : ℝ) ≤ n - k := by linarith
    positivity)
  have hterm : ∀ S ∈ powersetCard i (univ : Finset ι), ∀ T ∈ powersetCard k univ, ∀ a ∈ S \ T,
      ∀ b ∈ T \ S, Derives (System.ineqs (Set.range X)) (i + k) (min n (i + k - 2))
        (4 * wt n i k #(S ∩ T)) (C (wt n i k #(S ∩ T)) *
          ((X a - X b) ^ 2 * ((∏ j ∈ S.erase a, X j) * ∏ j ∈ T.erase b, X j))) := by
    intro S hS T hT a ha b hb
    rw [mem_powersetCard] at hS hT
    have hX : ∀ j, ∀ m, 0 ≤ (X j : MvPolynomial ι ℝ).coeff m := coeff_X_nonneg
    have hg := coeff_mul_nonneg (coeff_prod_nonneg (S.erase a) fun j _ ↦ hX j)
      (coeff_prod_nonneg (T.erase b) fun j _ ↦ hX j)
    have hgd := totalDegree_mul_le_of_le (totalDegree_prod_X (R := ℝ) (S.erase a) id).le
      (totalDegree_prod_X (R := ℝ) (T.erase b) id).le
    rw [card_erase_of_mem (mem_sdiff.1 ha).1, card_erase_of_mem (mem_sdiff.1 hb).1, hS.2,
      hT.2] at hgd
    have hgn := coeffNorm1_mul_le_of_le (coeffNorm1_prod_X (S.erase a) id).le
      (coeffNorm1_prod_X (T.erase b) id).le
    simp only [id_eq] at hgd hgn
    have ht : #(S ∩ T) < k := (card_lt_card ((ssubset_iff_of_subset inter_subset_right).2
      ⟨b, (mem_sdiff.1 hb).1, fun h ↦ (mem_sdiff.1 hb).2 (mem_inter.1 h).1⟩)).trans_eq hT.2
    have hw : 0 ≤ wt n i k #(S ∩ T) := div_nonneg hlam (sub_nonneg.2 (by exact_mod_cast ht.le))
    have h := (Derives.sq_sub_mul_of_coeff_nonneg a b hg (k := i + k - 2) (by omega)).C_mul hw
    rw [show i + k - 2 + 2 = i + k by omega] at h
    refine h.mono_size ?_
    have : coeffNorm1 ((∏ j ∈ S.erase a, (X j : MvPolynomial ι ℝ)) * ∏ j ∈ T.erase b, X j) ≤ 1 :=
      by linarith
    nlinarith
  refine (Derives.sum _ fun S hS ↦ Derives.sum _ fun T hT ↦ Derives.sum _ fun a ha ↦
    Derives.sum _ (hterm S hS T hT a ha)).mono_size ?_
  simp only [sum_const, nsmul_eq_mul]
  calc ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ,
        (#(S \ T) : ℝ) * (#(T \ S) * (4 * wt n i k #(S ∩ T)))
      ≤ ∑ S ∈ powersetCard i univ, ∑ _T ∈ powersetCard k univ, 4 * (i * lam n i k) :=
        sum_le_sum fun S hS ↦ sum_le_sum fun T hT ↦ by
          rw [mem_powersetCard] at hS hT
          have ht : #(S ∩ T) ≤ i := hS.2 ▸ card_le_card inter_subset_left
          rw [card_sdiff_eq hS.2, card_sdiff_eq (S := T) hT.2, inter_comm T S]
          have := mul_mul_wt (n := n) hik ht
          have : (0 : ℝ) ≤ #(S ∩ T) * lam n i k := mul_nonneg (Nat.cast_nonneg _) hlam
          nlinarith
    _ = n.choose i * n.choose k * (4 * (i * lam n i k)) := by
        simp only [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
        ring
    _ = 2 * (((k : ℝ) - i + 1) / (n - k)) := by
        have hni : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
        have hnk : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
        have : (n : ℝ) - k ≠ 0 := by linarith
        have : (i : ℝ) ≠ 0 := by linarith
        rw [lam]
        field_simp
        norm_num
    _ ≤ 2 * ((k : ℝ) - i + 1) := by
        gcongr
        exact div_le_self (by linarith) (by linarith)

/-! ### The means `E_j` -/

/-- The mean `E_j = e_j / binom(n, j)` of the elementary symmetric polynomial `e_j`. -/
private noncomputable def mean (j : ℕ) : MvPolynomial ι ℝ :=
  C ((Fintype.card ι).choose j : ℝ)⁻¹ * esymm ι ℝ j

omit [DecidableEq ι] in
private theorem coeff_mean_nonneg (j : ℕ) (m : ι →₀ ℕ) : 0 ≤ (mean (ι := ι) j).coeff m := by
  unfold mean esymm
  exact coeff_C_mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (coeff_sum_nonneg _ fun S _ ↦ coeff_prod_nonneg S fun i _ ↦ coeff_X_nonneg i) m

omit [DecidableEq ι] in
private theorem totalDegree_mean_le (j : ℕ) : (mean (ι := ι) j).totalDegree ≤ j :=
  (totalDegree_C_mul_le _ _).trans (totalDegree_esymm_le j)

omit [DecidableEq ι] in
private theorem coeffNorm1_mean_le (j : ℕ) : coeffNorm1 (mean (ι := ι) j) ≤ 1 :=
  Newton.coeffNorm1_C_inv_mul_esymm_le j

omit [DecidableEq ι] in
/-- `E_i E_n ≥ 0`, with `E_i E_n = ∑_{|S| = i} x_S² x_{Sᶜ} / binom(n, i)`, so with at most `n - i`
hypotheses in each term of the proof. -/
private theorem derives_mean_mul_mean_card {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ Fintype.card ι) :
    Derives (System.ineqs (Set.range X)) (i + Fintype.card ι)
      (min (Fintype.card ι) (i + Fintype.card ι - 2)) 1
      (mean i * mean (Fintype.card ι) : MvPolynomial ι ℝ) := by
  classical
  set n := Fintype.card ι
  have hterm : ∀ S ∈ powersetCard i (univ : Finset ι), Derives (System.ineqs (Set.range X))
      (i + n) (min n (i + n - 2)) 1
      ((∏ j ∈ S, X j) ^ 2 * ∏ j ∈ univ \ S, (X j : MvPolynomial ι ℝ)) := by
    intro S hS
    rw [mem_powersetCard] at hS
    have hd : (∏ j ∈ univ \ S, (X j : MvPolynomial ι ℝ)).totalDegree ≤ n - i := by
      have := totalDegree_prod_X (R := ℝ) (univ \ S) id
      simp only [id_eq] at this
      rw [this, card_univ_sdiff, hS.2]
    have h := (Derives.of_coeff_nonneg (coeff_prod_nonneg _ fun j _ ↦ coeff_X_nonneg j) hd).mul_left
      (IsSumSq.sq (∏ j ∈ S, (X j : MvPolynomial ι ℝ)))
    refine ((h.mono ?_ ?_).mono_width ?_)
    · have := totalDegree_pow_le_of_le 2 (totalDegree_prod_X (R := ℝ) S id).le
      simp only [id_eq] at this
      rw [hS.2] at this
      omega
    · rw [coeffNorm1_prod_X, mul_one]
      exact (coeffNorm1_pow_le_of_le (coeffNorm1_prod_X S id).le 2).trans (by norm_num)
    · omega
  have hsum := (Derives.sum _ hterm).C_mul (inv_nonneg.2 (Nat.cast_nonneg (n.choose i)))
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (by exact_mod_cast (Nat.choose_pos hin).ne')] at hsum
  refine hsum.congr ?_
  have hn : esymm ι ℝ n = ∏ j, X j := by
    rw [esymm, show n = #(univ : Finset ι) from card_univ.symm, powersetCard_self, sum_singleton]
  rw [mean, mean, hn, Nat.choose_self, Nat.cast_one, inv_one, map_one, one_mul, esymm, mul_assoc,
    sum_mul]
  refine congrArg _ (sum_congr rfl fun S _ ↦ ?_)
  rw [← prod_sdiff (subset_univ S)]
  ring

end Maclaurin

namespace Derives

variable {ι : Type*} [Fintype ι]

/-- **Newton's inequalities with a gap** `E_{i-1} E_{k+1} ≤ E_i E_k` for the means
`E_j = e_j / binom(n, j)` of the elementary symmetric polynomials of `n = |ι|` variables and
`1 ≤ i ≤ k`: from the hypotheses `xᵢ ≥ 0`, in degree `i + k`, with at most `min(n, i + k - 2)`
hypotheses in each term of the proof, and size `2 (k - i + 1)`. For `i = k` these are Newton's
inequalities
(`SoS.Derives.newton`, from no hypotheses).

Known; for Newton's inequalities with a gap, SoS proof in [FH14, Lemma 3], and for
`E_{k+1} ≤ E_1 E_k` and Newton's inequalities in [Fuj18, §§7–9]. -/
theorem newton_of_nonneg {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    Derives (System.ineqs (Set.range X)) (i + k) (min (Fintype.card ι) (i + k - 2))
      (2 * ((k : ℝ) - i + 1))
      (C ((Fintype.card ι).choose i : ℝ)⁻¹ * esymm ι ℝ i *
          (C ((Fintype.card ι).choose k : ℝ)⁻¹ * esymm ι ℝ k) -
        C ((Fintype.card ι).choose (i - 1) : ℝ)⁻¹ * esymm ι ℝ (i - 1) *
          (C ((Fintype.card ι).choose (k + 1) : ℝ)⁻¹ * esymm ι ℝ (k + 1))) := by
  classical
  have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
  have h0 : ∀ j, Fintype.card ι < j →
      (C ((Fintype.card ι).choose j : ℝ)⁻¹ * esymm ι ℝ j : MvPolynomial ι ℝ) = 0 := fun j hj ↦ by
    rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, inv_zero, map_zero, zero_mul]
  rcases lt_trichotomy k (Fintype.card ι) with hkn | hkn | hkn
  · rw [Maclaurin.esymm_sub_eq_cert hi hik hkn]
    exact Maclaurin.derives_cert hi hik hkn
  · -- `E_{n+1} = 0`.
    subst hkn
    rw [h0 _ (Nat.lt_succ_self _), mul_zero, sub_zero]
    exact (Maclaurin.derives_mean_mul_mean_card hi hik).mono_size (by linarith)
  · -- `E_k = E_{k+1} = 0`.
    rw [h0 k hkn, h0 (k + 1) (by omega), mul_zero, mul_zero, sub_zero]
    exact zero _ _ _ (by linarith)

end Derives

namespace Maclaurin

variable {ι : Type*} [Fintype ι]

/-- A product `E_{j₁}^{e₁} ⋯ E_{j₄}^{e₄}` of means is `≥ 0` from `xᵢ ≥ 0`, in degree `d = ∑ₜ eₜ jₜ`,
with at most `min(n, d)` hypotheses in each term of the proof, and size `1`: it has nonnegative
coefficients. -/
private theorem derives_mean_prod (j₁ j₂ j₃ j₄ e₁ e₂ e₃ e₄ : ℕ) :
    Derives (System.ineqs (Set.range X)) (e₁ * j₁ + e₂ * j₂ + e₃ * j₃ + e₄ * j₄)
      (min (Fintype.card ι) (e₁ * j₁ + e₂ * j₂ + e₃ * j₃ + e₄ * j₄)) 1
      (mean j₁ ^ e₁ * mean j₂ ^ e₂ * mean j₃ ^ e₃ * mean j₄ ^ e₄ : MvPolynomial ι ℝ) := by
  have hc := fun j e ↦ coeff_pow_nonneg (coeff_mean_nonneg (ι := ι) j) e
  have hd := fun j e ↦ totalDegree_pow_le_of_le e (totalDegree_mean_le (ι := ι) j)
  have hn := fun j e ↦ coeffNorm1_pow_le_of_le (coeffNorm1_mean_le (ι := ι) j) e
  refine (Derives.of_coeff_nonneg (coeff_mul_nonneg (coeff_mul_nonneg (coeff_mul_nonneg
    (hc j₁ e₁) (hc j₂ e₂)) (hc j₃ e₃)) (hc j₄ e₄)) (totalDegree_mul_le_of_le
    (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (hd j₁ e₁) (hd j₂ e₂)) (hd j₃ e₃))
    (hd j₄ e₄))).mono_size ?_
  have := coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le
    (hn j₁ e₁) (hn j₂ e₂)) (hn j₃ e₃)) (hn j₄ e₄)
  simpa using this

/-- The generalized Maclaurin inequality for `q = r + l` and `p = q + m`, with the terms of the
telescoping identity: Newton's inequalities with a gap times products of means. -/
private theorem maclaurin_aux (r l m : ℕ) :
    Derives (System.ineqs (Set.range X)) ((r + l) * (l + m))
      (min (Fintype.card ι) ((r + l) * (l + m) - 2)) (l * m * (l + m))
      (mean (r + l) ^ (l + m) - mean (r + l + m) ^ l * mean r ^ m : MvPolynomial ι ℝ) := by
  rw [← neg_sub, pow_mul_pow_sub_pow_eq_sum]
  simp only [← sum_neg_distrib]
  have hcard : (System.ineqs (Set.range (X : ι → MvPolynomial ι ℝ))).ineq.ncard =
      Fintype.card ι := by
    rw [show (System.ineqs (Set.range (X : ι → MvPolynomial ι ℝ))).ineq = Set.range X from rfl,
      Set.ncard_range_of_injective X_injective, Nat.card_eq_fintype_card]
  have hterm : ∀ a ∈ range l, ∀ b ∈ range m, Derives (System.ineqs (Set.range X))
      ((r + l) * (l + m)) (min (Fintype.card ι) ((r + l) * (l + m) - 2))
      (2 * ((l : ℝ) + b - a))
      (-((mean (r + a) * mean (r + l + b + 1) - mean (r + a + 1) * mean (r + l + b)) *
        (mean (r + a) ^ b * mean (r + a + 1) ^ (m - 1 - b) * mean (r + l + m) ^ (l - 1 - a) *
          mean (r + l) ^ a)) : MvPolynomial ι ℝ) := by
    intro a ha b hb
    rw [mem_range] at ha hb
    obtain ⟨l', rfl⟩ : ∃ l', l = a + 1 + l' := ⟨l - a - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = b + 1 + m' := ⟨m - b - 1, by omega⟩
    rw [show b + 1 + m' - 1 - b = m' by omega, show a + 1 + l' - 1 - a = l' by omega,
      ← neg_mul, neg_sub]
    have hN := Derives.newton_of_nonneg (ι := ι) (i := r + a + 1) (k := r + (a + 1 + l') + b)
      (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hN
    have h := (hN.mul (derives_mean_prod (ι := ι) (r + a) (r + a + 1) (r + (a + 1 + l') +
      (b + 1 + m')) (r + (a + 1 + l')) b m' l' a)).min_ncard (Set.finite_range X)
    rw [hcard] at h
    have hdeg : r + a + 1 + (r + (a + 1 + l') + b) + (b * (r + a) + m' * (r + a + 1) +
        l' * (r + (a + 1 + l') + (b + 1 + m')) + a * (r + (a + 1 + l'))) =
        (r + (a + 1 + l')) * (a + 1 + l' + (b + 1 + m')) := by ring
    rw [hdeg] at h
    refine ((h.mono_width ?_).mono_size ?_).congr ?_
    · rw [← hdeg]
      omega
    · push_cast
      linarith
    · rfl
  exact (Derives.sum (range l) fun a ha ↦ Derives.sum (range m) (hterm a ha)).mono_size
    (le_of_eq (sum_range_sum_range_two_mul l m))

end Maclaurin

namespace Derives

variable {ι : Type*} [Fintype ι]

/-- **Maclaurin's inequalities**, in the generalized form `E_p^{q-r} E_r^{p-q} ≤ E_q^{p-r}` for the
means `E_j = e_j / binom(n, j)` of the elementary symmetric polynomials of `n = |ι|` variables and
`r ≤ q ≤ p`: from the hypotheses `xᵢ ≥ 0`, in degree `d = q (p - r)`, with at most `min(n, d - 2)`
hypotheses in each term of the proof, and size `(p - q) (q - r) (p - r)`. For `r = 0` it is
`E_p^q ≤ E_q^p`, and for `r = q - 1`, `p = q + 1` Newton's inequality `E_{q-1} E_{q+1} ≤ E_q²`.

Known; SoS proof in [FH14, Theorem 5]. -/
theorem maclaurin {p q r : ℕ} (hrq : r ≤ q) (hqp : q ≤ p) :
    Derives (System.ineqs (Set.range X)) (q * (p - r)) (min (Fintype.card ι) (q * (p - r) - 2))
      (((p - q) * (q - r) * (p - r) : ℕ) : ℝ)
      ((C ((Fintype.card ι).choose q : ℝ)⁻¹ * esymm ι ℝ q) ^ (p - r) -
        (C ((Fintype.card ι).choose p : ℝ)⁻¹ * esymm ι ℝ p) ^ (q - r) *
          (C ((Fintype.card ι).choose r : ℝ)⁻¹ * esymm ι ℝ r) ^ (p - q)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hqp
  rw [show r + l + m - r = l + m by omega, show r + l - r = l by omega,
    show r + l + m - (r + l) = m by omega]
  refine (Maclaurin.maclaurin_aux r l m).mono_size (le_of_eq ?_)
  push_cast
  ring

end Derives

end SoS
