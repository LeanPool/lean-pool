/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.SharpWidthDrop
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding

/-!
# First-row height drop for all cores of height `2 ≤ h ≤ 7`

This file proves the first-row height drop for every partition `p ⊢ n` with height `2 ≤ h ≤ 7` and
first row `q ≥ h`.

* For `2 ≤ h ≤ 6` (`1 ≤ r ≤ 5`), every `(q, b)` with `r + 1 ≤ q` and `b ≤ q` satisfies the
  binomial test in `paper/paper.tex`: `q ≥ 25` by `sharp_width_drop_immanant_le`, and `q ≤ 24`
  by the
  descending-product form of `∏_{j < K} ρ_B(r, q, q, j) ≤ 1`.
* For `h = 7` (`r = 6`), every `(q, b)` with `7 ≤ q` and `b ≤ q` passes the same binomial test
  except the two pairs `(q, b) = (8, 8)` and `(q, b) = (10, 10)`.
* At `r = 6` and `q ∈ {8, 10}`, splitting a low-colour tensor into its `γ`-isotypic components
  reduces to single shapes `γ ⊆ (q^6)`. Every shape except `(8), (8, 1), (8, 2)` (at `q = 8`) and
  `(10)` (at `q = 10`) passes the original mixed-Pieri eigenvalue bound by monotonicity from the
  minimal passing shapes `(8, 3)`, `(8, 1, 1)`, and `(10, 1)`.
* On the four remaining restricted types, the product contraction inequality `E_q ≤ q E_1` in
  `paper/paper.tex` (proved without SVD via Gram–Schmidt orthogonalization of the `q`-rank
  slice) supplies a
  nonnegative correction whose repaired mixed eigenvalues are strictly positive on all nonempty
  horizontal removals.

## Main results

* `Lieb.Durfee.height_drop_of_core_le_six`: first-row height drop for `2 ≤ h ≤ 6` and `h ≤ q`.
* `Lieb.Durfee.height_drop_of_core_le_seven`: first-row height drop for `2 ≤ h ≤ 7` and `h ≤ q`.
-/

public section

open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD

namespace Lieb.Durfee

namespace HD7

section SmallBinomial

/-- Fast kernel-computable check of `∏_{j < K} (r + j)(2q - 2 - j) ≤ ∏_{j < K} (r + 3q - 2 -
j)(q - j)`. -/
def rhoProdLe (r q K : ℕ) : Bool :=
  let num := (List.range K).foldl (fun acc j => acc * ((r + j) * (2 * q - 2 - j))) 1
  let den := (List.range K).foldl (fun acc j => acc * ((r + 3 * q - 2 - j) * (q - j))) 1
  decide (num ≤ den)

private theorem foldl_mul_eq_prod (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun acc j => acc * f j) a = a * (l.map f).prod := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
    ring

private theorem list_range_prod_eq_finset_prod (f : ℕ → ℕ) (K : ℕ) :
    ((List.range K).map f).prod = ∏ j ∈ range K, f j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ih, Finset.prod_range_succ]

private theorem rhoProdLe_true_iff (r q K : ℕ) :
    rhoProdLe r q K = true ↔
      ∏ j ∈ range K, ((r + j) * (2 * q - 2 - j)) ≤
        ∏ j ∈ range K, ((r + 3 * q - 2 - j) * (q - j)) := by
  unfold rhoProdLe
  rw [foldl_mul_eq_prod, foldl_mul_eq_prod, one_mul, one_mul,
    list_range_prod_eq_finset_prod, list_range_prod_eq_finset_prod, decide_eq_true_eq]

private theorem prod_rhoB_self_le_one_of_nat {r q K : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) (hK : K ≤ q)
    (hle : ∏ j ∈ range K, ((r + j) * (2 * q - 2 - j)) ≤
      ∏ j ∈ range K, ((r + 3 * q - 2 - j) * (q - j))) :
    ∏ j ∈ range K, rhoB r q q j ≤ 1 := by
  have hden_pos : (0 : ℝ) < ∏ j ∈ range K, (((r + 3 * q - 2 - j) * (q - j) : ℕ) : ℝ) := by
    refine Finset.prod_pos fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have h1 : 0 < r + 3 * q - 2 - j := by omega
    have h2 : 0 < q - j := by omega
    exact_mod_cast Nat.mul_pos h1 h2
  have hmul : (∏ j ∈ range K, rhoB r q q j) *
      (∏ j ∈ range K, (((r + 3 * q - 2 - j) * (q - j) : ℕ) : ℝ)) =
      ∏ j ∈ range K, (((r + j) * (2 * q - 2 - j) : ℕ) : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    unfold rhoB
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    have h1 : (r : ℝ) + 2 * q + q - 2 - j ≠ 0 := by
      have : (j : ℝ) + 1 ≤ q := by exact_mod_cast (show j + 1 ≤ q by omega)
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have h2 : (q : ℝ) - j ≠ 0 := by
      have : (j : ℝ) + 1 ≤ q := by exact_mod_cast (show j + 1 ≤ q by omega)
      linarith
    have h3 : (r : ℝ) + 3 * q - 2 - j = (r : ℝ) + 2 * q + q - 2 - j := by ring
    have h4 : (2 : ℝ) * q - 2 - j = (q : ℝ) + q - 2 - j := by ring
    rw [h3, h4]
    field_simp
  have hleR : (∏ j ∈ range K, (((r + j) * (2 * q - 2 - j) : ℕ) : ℝ)) ≤
      ∏ j ∈ range K, (((r + 3 * q - 2 - j) * (q - j) : ℕ) : ℝ) := by
    exact_mod_cast hle
  exact le_of_mul_le_mul_right (by linarith) hden_pos

private theorem binomial_test_of_prod_rhoB_self_le_one {r q b K0 : ℕ}
    (hr : 1 ≤ r) (hq : 2 ≤ q) (hb : b ≤ q) (hK0q : K0 ≤ q)
    (hKK0 : 2 * (b / 2) ≤ K0) (hprod : ∏ j ∈ range K0, rhoB r q q j ≤ 1) :
    2 * (b / 2) = 0 ∨
      Nat.choose (r + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (q + b - 2) (2 * (b / 2)) ≤
        Nat.choose q (2 * (b / 2)) * Nat.choose (r + 2 * q + b - 2) (2 * (b / 2)) := by
  set K := 2 * (b / 2)
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · exact Or.inl h0
  right
  have hKb : K ≤ b := by omega
  have hlink := prod_rhoB_mul hr hq hb K hKb
  have hle1 : ∏ j ∈ range K, rhoB r q b j ≤ 1 := by
    have hstep : ∏ j ∈ range K, rhoB r q b j ≤ ∏ j ∈ range K, rhoB r q q j :=
      Finset.prod_le_prod₀ (fun j hj => (rhoB_pos hr hq hb (by
        have := Finset.mem_range.1 hj; omega)).le)
        (fun j hj => rhoB_le_rhoB_self hr hq hb (by have := Finset.mem_range.1 hj; omega))
    refine hstep.trans ?_
    have hposq : ∀ j, j < q → 0 < rhoB r q q j := fun j hj => rhoB_pos hr hq le_rfl hj
    by_cases hlast : rhoB r q q (K - 1) ≤ 1
    · refine Finset.prod_le_one₀ (fun j hj => (hposq j (by
        have := Finset.mem_range.1 hj; omega)).le) (fun j hj => ?_)
      have hj := Finset.mem_range.1 hj
      exact (rhoB_self_mono hr hq (by omega : j ≤ K - 1) (by omega)).trans hlast
    · replace hlast := not_le.1 hlast
      rw [← Finset.prod_range_mul_prod_Ico _ hKK0] at hprod
      have hIco : 1 ≤ ∏ j ∈ Finset.Ico K K0, rhoB r q q j := by
        have h := Finset.prod_le_prod₀ (s := Finset.Ico K K0) (f := fun _ => (1 : ℝ))
          (g := fun j => rhoB r q q j) (fun _ _ => zero_le_one) (fun j hj => by
            have hj := Finset.mem_Ico.1 hj
            exact (hlast.trans_le (rhoB_self_mono hr hq (by omega) (by omega))).le)
        simpa using h
      have hP0 : 0 ≤ ∏ j ∈ range K, rhoB r q q j := Finset.prod_nonneg fun j hj =>
        (hposq j (by have := Finset.mem_range.1 hj; omega)).le
      nlinarith
  have hC : (0 : ℝ) ≤ ((q.choose K : ℕ) : ℝ) * (((r + 2 * q + b - 2).choose K : ℕ) : ℝ) := by
    positivity
  have hfin : (((r + K - 1).choose K : ℕ) : ℝ) * (((q + b - 2).choose K : ℕ) : ℝ) ≤
      ((q.choose K : ℕ) : ℝ) * (((r + 2 * q + b - 2).choose K : ℕ) : ℝ) := by
    rw [← hlink]
    exact mul_le_of_le_one_left hC hle1
  exact_mod_cast hfin

private def checkLeFive : Bool :=
  (List.range 6).all fun r =>
    if r == 0 then true
    else (List.range 25).all fun q =>
      if q ≤ r then true else rhoProdLe r q (2 * (q / 2))

private theorem checkLeFive_eq_true : checkLeFive = true := by decide

private theorem rhoProdLe_of_le_five {r q : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (hqr : r + 1 ≤ q) (hq24 : q ≤ 24) :
    rhoProdLe r q (2 * (q / 2)) = true := by
  have h := checkLeFive_eq_true
  unfold checkLeFive at h
  rw [List.all_eq_true] at h
  have hr := h r (List.mem_range.2 (by omega))
  have hr0 : (r == 0) = false := by simp; omega
  rw [hr0] at hr
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hr
  have hq := hr q (List.mem_range.2 (by omega))
  have hqr' : ¬ q ≤ r := by omega
  simpa [hqr'] using hq

private def checkSixOther : Bool :=
  (List.range 25).all fun q =>
    if q ≤ 6 || q == 8 || q == 10 then true else rhoProdLe 6 q (2 * (q / 2))

private theorem checkSixOther_eq_true : checkSixOther = true := by decide

private theorem rhoProdLe_six_other {q : ℕ} (hq7 : 7 ≤ q) (hq24 : q ≤ 24)
    (hq8 : q ≠ 8) (hq10 : q ≠ 10) :
    rhoProdLe 6 q (2 * (q / 2)) = true := by
  have h := checkSixOther_eq_true
  unfold checkSixOther at h
  rw [List.all_eq_true] at h
  have hq := h q (List.mem_range.2 (by omega))
  have hcond : (q ≤ 6 || q == 8 || q == 10) = false := by
    simp [hq8, hq10]; omega
  simpa [hcond] using hq

private theorem rhoProdLe_six_8_6 : rhoProdLe 6 8 6 = true := by decide
private theorem rhoProdLe_six_10_8 : rhoProdLe 6 10 8 = true := by decide

theorem prod_rhoB_six_8_6 : ∏ j ∈ range 6, rhoB 6 8 8 j ≤ 1 :=
  prod_rhoB_self_le_one_of_nat (by omega) (by omega) (by omega)
    ((rhoProdLe_true_iff 6 8 6).1 rhoProdLe_six_8_6)

theorem prod_rhoB_six_10_8 : ∏ j ∈ range 8, rhoB 6 10 10 j ≤ 1 :=
  prod_rhoB_self_le_one_of_nat (by omega) (by omega) (by omega)
    ((rhoProdLe_true_iff 6 10 8).1 rhoProdLe_six_10_8)

theorem binomial_test_of_le_five {r q b : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (hqr : r + 1 ≤ q) (hb : b ≤ q) :
    2 * (b / 2) = 0 ∨
      Nat.choose (r + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (q + b - 2) (2 * (b / 2)) ≤
        Nat.choose q (2 * (b / 2)) * Nat.choose (r + 2 * q + b - 2) (2 * (b / 2)) := by
  by_cases hq25 : 25 ≤ q
  · exact (binomial_test_of_sharp_width r q b hr1 hb (by omega)).2
  · have hprod := prod_rhoB_self_le_one_of_nat hr1 (by omega) (by omega)
      ((rhoProdLe_true_iff r q (2 * (q / 2))).1 (rhoProdLe_of_le_five hr1 hr5 hqr (by omega)))
    exact binomial_test_of_prod_rhoB_self_le_one hr1 (by omega) hb (by omega) (by omega) hprod

theorem binomial_test_of_six_not_exc {q b : ℕ} (hq7 : 7 ≤ q) (hb : b ≤ q)
    (hnot : ¬ ((q = 8 ∧ b = 8) ∨ (q = 10 ∧ b = 10))) :
    2 * (b / 2) = 0 ∨
      Nat.choose (6 + 2 * (b / 2) - 1) (2 * (b / 2)) * Nat.choose (q + b - 2) (2 * (b / 2)) ≤
        Nat.choose q (2 * (b / 2)) * Nat.choose (6 + 2 * q + b - 2) (2 * (b / 2)) := by
  by_cases hq25 : 25 ≤ q
  · exact (binomial_test_of_sharp_width 6 q b (by omega) hb (by omega)).2
  · by_cases hq8 : q = 8
    · subst hq8
      have hb7 : b ≤ 7 := by omega
      exact binomial_test_of_prod_rhoB_self_le_one (by omega) (by omega) hb (by omega)
        (by omega) prod_rhoB_six_8_6
    · by_cases hq10 : q = 10
      · subst hq10
        have hb9 : b ≤ 9 := by omega
        exact binomial_test_of_prod_rhoB_self_le_one (by omega) (by omega) hb (by omega)
          (by omega) prod_rhoB_six_10_8
      · have hprod := prod_rhoB_self_le_one_of_nat (by omega) (by omega) (by omega)
          ((rhoProdLe_true_iff 6 q (2 * (q / 2))).1
            (rhoProdLe_six_other hq7 (by omega) hq8 hq10))
        exact binomial_test_of_prod_rhoB_self_le_one (by omega) (by omega) hb (by omega)
          (by omega) hprod

end SmallBinomial

section TraceRankBound

open scoped ComplexOrder

/-- Elementary Gram–Schmidt orthogonalization without square roots: any `q` vectors in `I → ℂ`
lie in the linear span of `q` pairwise orthogonal vectors. -/
private theorem exists_orthogonal_span {I : Type*} [Fintype I] :
    ∀ (q : ℕ) (v : Fin q → I → ℂ),
      ∃ (e : Fin q → I → ℂ) (c : Fin q → Fin q → ℂ),
        (∀ j k, j ≠ k → ∑ d : I, star (e j d) * e k d = 0) ∧
        (∀ m d, v m d = ∑ k : Fin q, c m k * e k d)
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun m => m.elim0⟩
  | q + 1, v => by
    classical
    obtain ⟨e0, c0, horth0, hspan0⟩ := exists_orthogonal_span q (fun j => v j.castSucc)
    let normSq : Fin q → ℂ := fun k => ∑ d : I, star (e0 k d) * e0 k d
    let coeff : Fin q → ℂ := fun k =>
      if normSq k = 0 then 0 else (∑ d : I, star (e0 k d) * v (Fin.last q) d) / normSq k
    let w : I → ℂ := fun d => v (Fin.last q) d - ∑ k : Fin q, coeff k * e0 k d
    have hnormSq_zero : ∀ k, normSq k = 0 → ∀ d, e0 k d = 0 := by
      intro k hk d
      have hre := congrArg Complex.re hk
      rw [Complex.zero_re, Complex.re_sum] at hre
      have hterm : ∀ x : I, (star (e0 k x) * e0 k x).re = ‖e0 k x‖ ^ 2 := fun x => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      simp_rw [hterm] at hre
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ‖e0 k x‖)).1 hre d
        (Finset.mem_univ d)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 h0)
    have hw_orth : ∀ j : Fin q, ∑ d : I, star (e0 j d) * w d = 0 := by
      intro j
      simp only [w, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∑ k : Fin q, ∑ d : I, star (e0 j d) * (coeff k * e0 k d) =
          coeff j * normSq j := by
        rw [Finset.sum_eq_single j]
        · simp only [normSq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
        · intro k _ hkj
          have : ∑ d : I, star (e0 j d) * (coeff k * e0 k d) =
              coeff k * ∑ d : I, star (e0 j d) * e0 k d := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
          rw [this, horth0 j k (Ne.symm hkj), mul_zero]
        · simp
      rw [hinner]
      by_cases hj : normSq j = 0
      · have h0 : ∀ d, e0 j d = 0 := hnormSq_zero j hj
        simp [h0, hj]
      · simp only [coeff, hj, ↓reduceIte, div_mul_cancel₀ _ hj, sub_self]
    refine ⟨Fin.snoc e0 w,
      Fin.snoc (fun m => Fin.snoc (c0 m) 0) (Fin.snoc coeff 1), ?_, ?_⟩
    · intro j k hjk
      revert hjk
      refine Fin.lastCases ?_ (fun j' => ?_) j <;> refine Fin.lastCases ?_ (fun k' => ?_) k
      · intro hjk; exact absurd rfl hjk
      · intro _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have h := congrArg star (hw_orth k')
        simp only [star_sum, star_mul', star_star, star_zero] at h
        rw [← h]
        exact Finset.sum_congr rfl fun d _ => mul_comm _ _
      · intro _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact hw_orth j'
      · intro hjk
        simp only [Fin.snoc_castSucc]
        exact horth0 j' k' fun h => hjk (congrArg Fin.castSucc h)
    · intro m d
      rw [Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun m' => ?_) m
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, one_mul, w]
        ring
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
        exact hspan0 m' d

/-- **Rank-trace inequality**: if `M c d = ∑_{k < q} u k c * v k d`, then
`|Tr M|² ≤ q ‖M‖_HS²` (stated directly in `ℂ` with `ComplexOrder`). -/
theorem trace_sq_le_rank_mul_hs {I : Type*} [Fintype I] {q : ℕ}
    (u v : Fin q → I → ℂ) (M : I → I → ℂ) (hM : ∀ c d, M c d = ∑ k : Fin q, u k c * v k d) :
    star (∑ c : I, M c c) * (∑ c : I, M c c) ≤
      (q : ℂ) * ∑ c : I, ∑ d : I, star (M c d) * M c d := by
  classical
  obtain ⟨e, coeff, horth, hspan⟩ := exists_orthogonal_span q v
  set a : Fin q → I → ℂ := fun k c => ∑ m : Fin q, u m c * coeff m k with ha_def
  have hMa : ∀ c d, M c d = ∑ k : Fin q, a k c * e k d := by
    intro c d
    rw [hM c d]
    simp_rw [hspan, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ha_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hstar_self : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- Expand ‖M‖_HS² by orthogonality of `e`
  have hHS : ∑ c : I, ∑ d : I, star (M c d) * M c d =
      ((∑ k : Fin q, (∑ c : I, ‖a k c‖ ^ 2) * (∑ d : I, ‖e k d‖ ^ 2) : ℝ) : ℂ) := by
    have hrow : ∀ c : I, ∑ d : I, star (M c d) * M c d =
        ∑ k : Fin q, (star (a k c) * a k c) * (∑ d : I, star (e k d) * e k d) := by
      intro c
      simp_rw [hMa c, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun d _ => by ring
      · intro k _ hkj
        have hfact : ∑ d : I, star (e j d) * star (a j c) * (a k c * e k d) =
            (star (a j c) * a k c) * ∑ d : I, star (e j d) * e k d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
        rw [hfact, horth j k (Ne.symm hkj), mul_zero]
      · simp
    simp_rw [hrow]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hstar_self]
    push_cast
    rfl
  -- Bound |Tr M|² in ℝ by two applications of Cauchy–Schwarz
  have hTrR : ‖∑ c : I, M c c‖ ^ 2 ≤
      (q : ℝ) * ∑ k : Fin q, (∑ c : I, ‖a k c‖ ^ 2) * (∑ d : I, ‖e k d‖ ^ 2) := by
    have hTr_eq : ∑ c : I, M c c = ∑ k : Fin q, ∑ c : I, a k c * e k c := by
      simp_rw [hMa]; rw [Finset.sum_comm]
    rw [hTr_eq]
    have h1 : ‖∑ k : Fin q, ∑ c : I, a k c * e k c‖ ≤ ∑ k : Fin q, ‖∑ c : I, a k c * e k c‖ :=
      norm_sum_le _ _
    have h2 : (∑ k : Fin q, ‖∑ c : I, a k c * e k c‖) ^ 2 ≤
        (q : ℝ) * ∑ k : Fin q, ‖∑ c : I, a k c * e k c‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin q))
        (fun _ => (1 : ℝ)) (fun k => ‖∑ c : I, a k c * e k c‖)
      simpa using hcs
    have h3 : ∀ k : Fin q, ‖∑ c : I, a k c * e k c‖ ^ 2 ≤
        (∑ c : I, ‖a k c‖ ^ 2) * (∑ c : I, ‖e k c‖ ^ 2) := by
      intro k
      have hle1 : ‖∑ c : I, a k c * e k c‖ ≤ ∑ c : I, ‖a k c‖ * ‖e k c‖ := by
        calc ‖∑ c : I, a k c * e k c‖ ≤ ∑ c : I, ‖a k c * e k c‖ := norm_sum_le _ _
          _ = ∑ c : I, ‖a k c‖ * ‖e k c‖ := by simp_rw [norm_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I)
        (fun c => ‖a k c‖) (fun c => ‖e k c‖)
      have hsq : ‖∑ c : I, a k c * e k c‖ ^ 2 ≤ (∑ c : I, ‖a k c‖ * ‖e k c‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle1 2
      exact hsq.trans hcs
    calc ‖∑ k : Fin q, ∑ c : I, a k c * e k c‖ ^ 2
        ≤ (∑ k : Fin q, ‖∑ c : I, a k c * e k c‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (q : ℝ) * ∑ k : Fin q, ‖∑ c : I, a k c * e k c‖ ^ 2 := h2
      _ ≤ (q : ℝ) * ∑ k : Fin q, (∑ c : I, ‖a k c‖ ^ 2) * (∑ d : I, ‖e k d‖ ^ 2) := by
          gcongr with k
          exact h3 k
  rw [hstar_self, hHS, show ((q : ℂ) * ((∑ k : Fin q, (∑ c : I, ‖a k c‖ ^ 2) *
      (∑ d : I, ‖e k d‖ ^ 2) : ℝ) : ℂ)) =
      (((q : ℝ) * ∑ k : Fin q, (∑ c : I, ‖a k c‖ ^ 2) * (∑ d : I, ‖e k d‖ ^ 2) : ℝ) : ℂ) from by
        push_cast; rfl]
  exact Complex.real_le_real.2 hTrR

/-- A right tensor `w` is a symmetrized product of `q` vectors in `ℂ^D`. -/
def IsSymProdT {q D : ℕ} (w : (Fin q → Fin D) → ℂ) : Prop :=
  ∃ y : Fin q → Fin D → ℂ, ∀ c : Fin q → Fin D,
    w c = (q.factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin q), ∏ j : Fin q, y j (c (τ j))

theorem isSymT_of_isSymProdT {q D : ℕ} {w : (Fin q → Fin D) → ℂ} (hw : IsSymProdT w) :
    IsSymT w := by
  obtain ⟨y, hy⟩ := hw
  intro τ0 c
  rw [hy, hy]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ0) _ _ (fun τ => by simp [Perm.mul_apply])

theorem isSymProdT_wLow {q d : ℕ} (hqd : q ≤ d) {w : (Fin q → Fin d) → ℂ} (hw : IsSymProdT w) :
    IsSymProdT (wLow hqd w) := by
  obtain ⟨y, hy⟩ := hw
  exact ⟨fun j a => y j (Fin.castLE hqd a), fun c => hy (Fin.castLE hqd ∘ c)⟩

/-- The single-pair matching `l₀ ↦ some j₀`. -/
def singleM {s q : ℕ} (l₀ : Fin s) (j₀ : Fin q) : Fin s → Option (Fin q) :=
  fun l => if l = l₀ then some j₀ else none

theorem isPInj_singleM {s q : ℕ} (l₀ : Fin s) (j₀ : Fin q) : IsPInj (singleM l₀ j₀) := by
  intro l l' j h h'
  simp only [singleM] at h h'
  split_ifs at h h' with h1 h2
  rw [h1, h2]

theorem msupp_singleM {s q : ℕ} (l₀ : Fin s) (j₀ : Fin q) : msupp (singleM l₀ j₀) = {l₀} := by
  ext l
  simp only [mem_msupp, singleM, Finset.mem_singleton]
  split_ifs with h <;> simp [h]

/-- **Single-matching Schmidt rank bound**: for a full matching `M` of size `q` with
`M l₀ = some j₀` and a symmetrized product `w`, `mVal a w M ≤ q * mVal a w (singleM l₀ j₀)`. -/
theorem mVal_full_le_q_mul_single {s q : ℕ} (a : (Fin s → Fin q) → ℂ)
    (w : (Fin q → Fin q) → ℂ) (hw : IsSymProdT w)
    {M : Fin s → Option (Fin q)} (hM : IsPInj M) (hMq : (msupp M).card = q)
    {l₀ : Fin s} {j₀ : Fin q} (hM0 : M l₀ = some j₀) :
    mVal a w M ≤ (q : ℂ) * mVal a w (singleM l₀ j₀) := by
  obtain ⟨y, hy⟩ := hw
  -- Construct the bijection `σ : Fin q ≃ {l : Fin s // l ∈ msupp M}` inverse to `M`
  have hsurj : ∀ j : Fin q, ∃ l ∈ msupp M, M l = some j := by
    have hinj : Set.InjOn (fun l => (M l).getD j₀) (msupp M : Set (Fin s)) := by
      intro l hl l' hl' he
      simp only [msupp, Finset.coe_filter, Finset.mem_univ, true_and] at hl hl'
      obtain ⟨j1, hj1⟩ := Option.isSome_iff_exists.1 hl
      obtain ⟨j2, hj2⟩ := Option.isSome_iff_exists.1 hl'
      simp only [hj1, hj2, Option.getD_some] at he
      subst he; exact hM _ _ _ hj1 hj2
    have hcard : ((msupp M).image (fun l => (M l).getD j₀)).card = Fintype.card (Fin q) := by
      rw [Finset.card_image_of_injOn hinj, hMq, Fintype.card_fin]
    have himg : (msupp M).image (fun l => (M l).getD j₀) = univ :=
      Finset.eq_univ_of_card _ hcard
    intro j
    have hj : j ∈ (msupp M).image (fun l => (M l).getD j₀) := by rw [himg]; exact Finset.mem_univ j
    obtain ⟨l, hl, hlj⟩ := Finset.mem_image.1 hj
    simp only [msupp, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 hl
    simp only [hj', Option.getD_some] at hlj
    subst hlj
    exact ⟨l, by simp [msupp, hj'], hj'⟩
  -- Define `σ : Fin q → Fin s` with `M (σ j) = some j`
  choose σ hσ_mem hσ_eq using hsurj
  have hσ_inj : Function.Injective σ := fun j1 j2 h => by
    have := hσ_eq j1; rw [h, hσ_eq j2] at this; exact Option.some_injective _ this.symm
  have hσ_j0 : σ j₀ = l₀ := hM _ _ _ (hσ_eq j₀) hM0
  have hmem_iff : ∀ l, l ∈ msupp M ↔ ∃ j, σ j = l := by
    intro l
    constructor
    · intro hl
      simp only [msupp, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hl
      exact ⟨j, hM _ _ _ (hσ_eq j) hj⟩
    · rintro ⟨j, rfl⟩; exact hσ_mem j
  -- Equivalence splitting `Fin s` into `{l // l ∉ msupp M} ⊕ Fin q`
  let eL : Fin q ≃ {l : Fin s // ¬ l ∉ msupp M} :=
    Equiv.ofBijective (fun j => ⟨σ j, not_not.2 (hσ_mem j)⟩)
      ⟨fun j1 j2 h => hσ_inj (congrArg Subtype.val h),
        fun ⟨l, hl⟩ => by obtain ⟨j, hj⟩ := (hmem_iff l).1 (not_not.1 hl); exact ⟨j,
          Subtype.ext hj⟩⟩
  let eS : {l : Fin s // l ∉ msupp M} ⊕ Fin q ≃ Fin s :=
    (Equiv.sumCongr (Equiv.refl _) eL).trans (Equiv.sumCompl (fun l => l ∉ msupp M))
  have heS_inr : ∀ j : Fin q, eS (Sum.inr j) = σ j := fun j => rfl
  have heS_inl : ∀ l : {l : Fin s // l ∉ msupp M}, eS (Sum.inl l) = l.val := fun l => rfl
  -- Merge `(f_out, c)` into `Fin s → Fin q`
  let merge : ({l : Fin s // l ∉ msupp M} → Fin q) → (Fin q → Fin q) → (Fin s → Fin q) :=
    fun f_out c l => Sum.elim f_out c (eS.symm l)
  have hmerge_σ : ∀ f_out c j, merge f_out c (σ j) = c j := by
    intro f_out c j
    simp only [merge, ← heS_inr j, Equiv.symm_apply_apply, Sum.elim_inr]
  have hmerge_out : ∀ f_out c (l : {l : Fin s // l ∉ msupp M}), merge f_out c l.val = f_out l := by
    intro f_out c l
    simp only [merge, ← heS_inl l, Equiv.symm_apply_apply, Sum.elim_inl]
  have hsum_split : ∀ (F : (Fin s → Fin q) → ℂ),
      ∑ f : Fin s → Fin q, F f =
        ∑ f_out : {l : Fin s // l ∉ msupp M} → Fin q, ∑ c : Fin q → Fin q, F (merge f_out c) := by
    intro F
    rw [← Fintype.sum_prod_type']
    let eF : (({l : Fin s // l ∉ msupp M} → Fin q) × (Fin q → Fin q)) ≃ (Fin s → Fin q) :=
      (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr eS (Equiv.refl _))
    exact (Fintype.sum_equiv eF (fun p => F (merge p.1 p.2)) F fun p => rfl).symm
  -- Helper: insert value `x` at `j₀` into `c' : {j : Fin q // j ≠ j₀} → Fin q`
  let ins : Fin q → ({j : Fin q // j ≠ j₀} → Fin q) → (Fin q → Fin q) :=
    fun x c' j => if h : j = j₀ then x else c' ⟨j, h⟩
  have hins_eq : ∀ x c', ins x c' j₀ = x := fun x c' => by simp [ins]
  have hins_ne : ∀ x c' {j} (hj : j ≠ j₀), ins x c' j = c' ⟨j, hj⟩ := fun x c' j hj => by
    simp [ins, hj]
  have hsum_ins : ∀ (F : (Fin q → Fin q) → ℂ),
      ∑ c : Fin q → Fin q, F c =
        ∑ c' : {j : Fin q // j ≠ j₀} → Fin q, ∑ x : Fin q, F (ins x c') := by
    intro F
    rw [← Fintype.sum_prod_type']
    let eQ : (({j : Fin q // j ≠ j₀} → Fin q) × Fin q) ≃ (Fin q → Fin q) :=
      { toFun := fun p => ins p.2 p.1
        invFun := fun c => (fun j => c j.val, c j₀)
        left_inv := fun ⟨c', x⟩ => by
          ext j
          · simp [ins, j.property]
          · simp [ins]
        right_inv := fun c => by
          funext j; by_cases hj : j = j₀ <;> simp [ins, hj] }
    exact (Fintype.sum_equiv eQ (fun p => F (ins p.2 p.1)) F fun p => rfl).symm
  -- Step 1: Express `mVal a w M` as `∑ f_out, star (C f_out) * C f_out`
  let C : ({l : Fin s // l ∉ msupp M} → Fin q) → ℂ := fun f_out =>
    ∑ c : Fin q → Fin q, a (merge f_out c) * star (w c)
  have hmVal_M : mVal a w M = ∑ f_out, star (C f_out) * C f_out := by
    unfold mVal
    rw [hsum_split]
    refine Finset.sum_congr rfl fun f_out _ => ?_
    have hL : ∀ c g, mLeft M (merge f_out c) g = merge f_out g := by
      intro c g; funext l
      by_cases hl : l ∈ msupp M
      · obtain ⟨j, rfl⟩ := (hmem_iff l).1 hl
        rw [mLeft_of_some (hσ_eq j), hmerge_σ]
      · have hnone : M l = none := Option.not_isSome_iff_eq_none.1 (by simpa [msupp] using hl)
        rw [mLeft_of_none hnone, hmerge_out f_out c ⟨l, hl⟩, hmerge_out f_out g ⟨l, hl⟩]
    have hR : ∀ c g, mRight M (merge f_out c) g = c := by
      intro c g; funext j
      rw [mRight_of_some hM (hσ_eq j), hmerge_σ]
    simp only [hL, hR]
    simp only [C, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => by ring
  -- Step 2: Express `mVal a w (singleM l₀ j₀)` via the matrix `A f_out c' d'`
  let A : ({l : Fin s // l ∉ msupp M} → Fin q) →
      ({j : Fin q // j ≠ j₀} → Fin q) → ({j : Fin q // j ≠ j₀} → Fin q) → ℂ :=
    fun f_out c' d' => ∑ x : Fin q, a (merge f_out (ins x c')) * star (w (ins x d'))
  have hmVal_single : mVal a w (singleM l₀ j₀) =
      ∑ f_out, ∑ c', ∑ d', star (A f_out c' d') * A f_out c' d' := by
    unfold mVal
    rw [hsum_split]
    refine Finset.sum_congr rfl fun f_out _ => ?_
    rw [hsum_ins]
    refine Finset.sum_congr rfl fun c' _ => ?_
    conv_lhs => enter [2, x]; rw [hsum_ins]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ => ?_
    have hL : ∀ x z, mLeft (singleM l₀ j₀) (merge f_out (ins x c')) (ins z d') =
        merge f_out (ins z c') := by
      intro x z; funext l
      by_cases hl : l = l₀
      · rw [hl, mLeft_of_some (show singleM l₀ j₀ l₀ = some j₀ by simp [singleM]),
          ← hσ_j0, hmerge_σ, hins_eq, hins_eq]
      · rw [mLeft_of_none (show singleM l₀ j₀ l = none by simp [singleM, hl])]
        by_cases hm : l ∈ msupp M
        · obtain ⟨j, rfl⟩ := (hmem_iff l).1 hm
          have hj : j ≠ j₀ := fun h => hl (by rw [← hσ_j0, h])
          rw [hmerge_σ, hmerge_σ, hins_ne _ _ hj, hins_ne _ _ hj]
        · rw [hmerge_out f_out _ ⟨l, hm⟩, hmerge_out f_out _ ⟨l, hm⟩]
    have hR : ∀ x z, mRight (singleM l₀ j₀) (merge f_out (ins x c')) (ins z d') = ins x d' := by
      intro x z; funext j
      by_cases hj : j = j₀
      · rw [hj, mRight_of_some (isPInj_singleM l₀ j₀) (show singleM l₀ j₀ l₀ =
          some j₀ by simp [singleM]),
          ← hσ_j0, hmerge_σ, hins_eq, hins_eq]
      · rw [mRight_of_not (fun l hl => by
          simp only [singleM] at hl
          split_ifs at hl
          exact hj (Option.some_injective _ hl).symm), hins_ne _ _ hj, hins_ne _ _ hj]
    simp only [hL, hR, A, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
  -- Step 3: Trace of `A f_out` is `C f_out`, and `A f_out` is a sum of `q` rank-one terms
  have hTr : ∀ f_out, ∑ c', A f_out c' c' = C f_out := fun f_out => by
    simp only [A, C]
    exact (hsum_ins (fun c => a (merge f_out c) * star (w c))).symm
  -- Factor `w (ins x d') = ∑ k : Fin q, y k x * ψ' k d'`
  let ψ' : Fin q → ({j : Fin q // j ≠ j₀} → Fin q) → ℂ := fun k d' =>
    (q.factorial : ℂ)⁻¹ * ∑ τ ∈ univ.filter (fun τ : Perm (Fin q) => τ k = j₀),
      ∏ j ∈ univ.erase k, y j (ins j₀ d' (τ j))
  have hw_factor : ∀ x d', w (ins x d') = ∑ k : Fin q, y k x * ψ' k d' := by
    intro x d'
    rw [hy]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ : Perm (Fin q) => τ⁻¹ j₀)
      (t := (univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : univ.filter (fun τ : Perm (Fin q) => τ⁻¹ j₀ = k) =
        univ.filter (fun τ : Perm (Fin q) => τ k = j₀) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by rw [← h]; simp, fun h => by rw [← h]; simp⟩
    rw [hfilt]
    simp only [ψ']
    rw [mul_left_comm, Finset.mul_sum (univ.filter (fun τ : Perm (Fin q) => τ k = j₀)) _ (y k x)]
    refine congrArg ((q.factorial : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun τ hτ => ?_)
    have hτk : τ k = j₀ := (Finset.mem_filter.1 hτ).2
    rw [← Finset.mul_prod_erase univ (fun j => y j (ins x d' (τ j))) (Finset.mem_univ k),
      hτk, hins_eq]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
    have hτj : τ j ≠ j₀ := fun h => hjk (τ.injective (h.trans hτk.symm))
    rw [hins_ne x d' hτj, hins_ne j₀ d' hτj]
  -- Apply `trace_sq_le_rank_mul_hs` to each `A f_out`
  rw [hmVal_M, hmVal_single, Finset.mul_sum]
  refine Finset.sum_le_sum fun f_out _ => ?_
  rw [← hTr f_out]
  refine trace_sq_le_rank_mul_hs
    (fun k c' => ∑ x : Fin q, a (merge f_out (ins x c')) * star (y k x))
    (fun k d' => star (ψ' k d')) (A f_out) fun c' d' => ?_
  simp only [A, hw_factor, star_sum, star_mul', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The sum of `mVal a w M` over all partial injections `M : Fin s ⇀ Fin q` of size `k`. -/
noncomputable def mSum {s q : ℕ} (k : ℕ) (a : (Fin s → Fin q) → ℂ) (w : (Fin q → Fin q) → ℂ) : ℂ :=
  ∑ M ∈ univ.filter (fun M : Fin s → Option (Fin q) => IsPInj M ∧ (msupp M).card = k),
    mVal a w M

private theorem full_matching_hits_every_column {s q : ℕ} {M : Fin s → Option (Fin q)}
    (hM : IsPInj M) (hsize : (msupp M).card = q) (j₀ : Fin q) :
    ∃ l₀ : Fin s, M l₀ = some j₀ := by
  have hinj : Set.InjOn (fun l => (M l).getD j₀) (msupp M : Set (Fin s)) := by
    intro l hl l' hl' he
    simp only [msupp, Finset.coe_filter, Finset.mem_univ, true_and] at hl hl'
    obtain ⟨j1, hj1⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨j2, hj2⟩ := Option.isSome_iff_exists.1 hl'
    simp only [hj1, hj2, Option.getD_some] at he
    subst he; exact hM _ _ _ hj1 hj2
  have hcard : ((msupp M).image (fun l => (M l).getD j₀)).card = Fintype.card (Fin q) := by
    rw [Finset.card_image_of_injOn hinj, hsize, Fintype.card_fin]
  have himg : (msupp M).image (fun l => (M l).getD j₀) = univ :=
    Finset.eq_univ_of_card _ hcard
  have hj : j₀ ∈ (msupp M).image (fun l => (M l).getD j₀) :=
    by rw [himg]; exact Finset.mem_univ j₀
  obtain ⟨l, hl, hlj⟩ := Finset.mem_image.1 hj
  simp only [msupp, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 hl
  simp only [hj', Option.getD_some] at hlj
  subst hlj; exact ⟨l, hj'⟩

private theorem card_full_matching_fiber {s q : ℕ} (l₀ : Fin s) (j₀ : Fin q) :
    let Fq := univ.filter (fun M : Fin s → Option (Fin q) => IsPInj M ∧ (msupp M).card = q)
    (Fq.filter (fun M => M l₀ = some j₀)).card = (s - 1).descFactorial (q - 1) := by
  intro Fq
  have hex : ∀ M ∈ Fq, ∀ j : Fin q, ∃ l : Fin s, M l = some j := by
    intro M hM j
    simp only [Fq, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    exact full_matching_hits_every_column hM.1 hM.2 j
  rw [← Fintype.card_coe]
  let invM (f : {j : Fin q // j ≠ j₀} ↪ {l : Fin s // l ≠ l₀}) : Fin s → Option (Fin q) :=
    fun l => if l = l₀ then some j₀
      else if h : ∃ j : {j : Fin q // j ≠ j₀}, (f j).val = l then some h.choose.val else none
  have hinvM_mem : ∀ f, invM f ∈ Fq.filter (fun M => M l₀ = some j₀) := by
    intro f
    simp only [Finset.mem_filter, Fq, Finset.mem_univ, true_and]
    have hM0 : invM f l₀ = some j₀ := by simp [invM]
    have hP : IsPInj (invM f) := by
      intro l1 l2 j h1 h2
      simp only [invM] at h1 h2
      by_cases hl1 : l1 = l₀ <;> by_cases hl2 : l2 = l₀
      · rw [hl1, hl2]
      · simp only [hl1, hl2, ↓reduceIte] at h1 h2
        split_ifs at h2 with hex2
        have := Option.some_injective _ (h1.trans h2.symm)
        exact absurd this.symm hex2.choose.property
      · simp only [hl1, hl2, ↓reduceIte] at h1 h2
        split_ifs at h1 with hex1
        have := Option.some_injective _ (h1.trans h2.symm)
        exact absurd this hex1.choose.property
      · simp only [hl1, hl2, ↓reduceIte] at h1 h2
        split_ifs at h1 with hex1
        split_ifs at h2 with hex2
        have hjeq : hex1.choose = hex2.choose :=
          Subtype.ext (Option.some_injective _ (h1.trans h2.symm))
        rw [← hex1.choose_spec, ← hex2.choose_spec, hjeq]
    have hsupp : msupp (invM f) = insert l₀ (univ.image (fun j : {j : Fin q // j ≠ j₀} =>
      (f j).val)) := by
      ext l
      simp only [msupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, invM]
      by_cases hl : l = l₀
      · simp [hl]
      · simp only [hl, ↓reduceIte, false_or]
        split_ifs with h <;> simp [h]
    have hnotmem : l₀ ∉ univ.image (fun j : {j : Fin q // j ≠ j₀} => (f j).val) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j; exact (f j).property
    have hcard : (msupp (invM f)).card = q := by
      rw [hsupp, Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ (fun j1 j2 h => f.injective (Subtype.ext h)),
        Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have := j₀.isLt
      omega
    exact ⟨⟨hP, hcard⟩, hM0⟩
  let toEmb (M : Fin s → Option (Fin q)) (hM : M ∈ Fq.filter (fun M => M l₀ = some j₀)) :
      {j : Fin q // j ≠ j₀} ↪ {l : Fin s // l ≠ l₀} :=
    have hMF : M ∈ Fq := (Finset.mem_filter.1 hM).1
    have hMl0 : M l₀ = some j₀ := (Finset.mem_filter.1 hM).2
    ⟨fun j => ⟨(hex M hMF j.val).choose, fun h => by
      have hspec := (hex M hMF j.val).choose_spec
      rw [h, hMl0] at hspec
      exact j.property (Option.some_injective _ hspec).symm⟩,
    fun j1 j2 h => Subtype.ext (by
      have h1 := (hex M hMF j1.val).choose_spec
      have h2 := (hex M hMF j2.val).choose_spec
      have heq : (hex M hMF j1.val).choose = (hex M hMF j2.val).choose := congrArg Subtype.val h
      rw [heq] at h1
      exact Option.some_injective _ (h1.symm.trans h2))⟩
  let e : {M // M ∈ Fq.filter (fun M => M l₀ = some j₀)} ≃
      ({j : Fin q // j ≠ j₀} ↪ {l : Fin s // l ≠ l₀}) :=
    { toFun := fun M => toEmb M.val M.property
      invFun := fun f => ⟨invM f, hinvM_mem f⟩
      left_inv := fun ⟨M, hM⟩ => by
        apply Subtype.ext
        have hMF : M ∈ Fq := (Finset.mem_filter.1 hM).1
        have hMl0 : M l₀ = some j₀ := (Finset.mem_filter.1 hM).2
        have hP : IsPInj M := (Finset.mem_filter.1 hMF).2.1
        funext l
        simp only [invM]
        by_cases hl : l = l₀
        · subst hl; simp [hMl0]
        · simp only [hl, ↓reduceIte]
          split_ifs with h
          · have hspec := (hex M hMF h.choose.val).choose_spec
            have hval : (hex M hMF h.choose.val).choose = l := h.choose_spec
            rw [hval] at hspec
            exact hspec.symm
          · symm
            by_contra hne
            obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
            have hj0 : j ≠ j₀ := fun he => hl (hP l l₀ j hj (he ▸ hMl0))
            apply h
            refine ⟨⟨j, hj0⟩, hP _ l j (hex M hMF j).choose_spec hj⟩
      right_inv := fun f => by
        apply Function.Embedding.ext
        intro j
        apply Subtype.ext
        have hMF : invM f ∈ Fq := (Finset.mem_filter.1 (hinvM_mem f)).1
        have hspec : invM f (hex (invM f) hMF j.val).choose = some j.val :=
          (hex (invM f) hMF j.val).choose_spec
        change (hex (invM f) hMF j.val).choose = (f j).val
        simp only [invM] at hspec
        split_ifs at hspec with hl0 hex1
        · exact absurd (Option.some_injective _ hspec).symm j.property
        · have hjeq : hex1.choose = j := Subtype.ext (Option.some_injective _ hspec)
          exact (hjeq ▸ hex1.choose_spec).symm }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_subtype_compl,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_unique,
    Fintype.card_unique]

/-- **Averaged product contraction inequality**: for `1 ≤ q ≤ s` and a symmetrized product `w`,
`mSum q a w / s^{\underline q} ≤ mSum 1 a w / s`. -/
theorem mSum_q_div_le_mSum_one_div {s q : ℕ} (hq : 1 ≤ q) (hqs : q ≤ s)
    (a : (Fin s → Fin q) → ℂ) (w : (Fin q → Fin q) → ℂ) (hw : IsSymProdT w) :
    mSum q a w / (s.descFactorial q : ℂ) ≤ mSum 1 a w / (s : ℂ) := by
  set Fq := univ.filter (fun M : Fin s → Option (Fin q) => IsPInj M ∧ (msupp M).card = q)
  have hex : ∀ M ∈ Fq, ∀ j : Fin q, ∃ l : Fin s, M l = some j := by
    intro M hM j
    simp only [Fq, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    exact full_matching_hits_every_column hM.1 hM.2 j
  -- Sum the single-matching bound over `M ∈ Fq` and `j₀ : Fin q`
  have hsum_le : ∑ M ∈ Fq, ∑ j₀ : Fin q, mVal a w M ≤
      ∑ M ∈ Fq, ∑ j₀ : Fin q, (q : ℂ) * ∑ l₀ : Fin s,
        if M l₀ = some j₀ then mVal a w (singleM l₀ j₀) else 0 := by
    refine Finset.sum_le_sum fun M hM => Finset.sum_le_sum fun j₀ _ => ?_
    obtain ⟨l₀, hl₀⟩ := hex M hM j₀
    have hM' := (Finset.mem_filter.1 hM).2
    rw [Finset.sum_eq_single l₀]
    · simp only [hl₀, ↓reduceIte]
      exact mVal_full_le_q_mul_single a w hw hM'.1 hM'.2 hl₀
    · intro l _ hne
      rw [ite_eq_right fun h => hne (hM'.1 l l₀ j₀ h hl₀)]
    · simp
  -- Simplify LHS to `q * mSum q a w`
  have hLHS : ∑ M ∈ Fq, ∑ _j₀ : Fin q, mVal a w M = (q : ℂ) * mSum q a w := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, mSum, Fq]
  -- Simplify RHS to `q * (s - 1).descFactorial (q - 1) * mSum 1 a w`
  have hfiber : ∀ (l₀ : Fin s) (j₀ : Fin q),
      (Fq.filter (fun M => M l₀ = some j₀)).card = (s - 1).descFactorial (q - 1) :=
    card_full_matching_fiber
  have hmSum1 : mSum 1 a w = ∑ l₀ : Fin s, ∑ j₀ : Fin q, mVal a w (singleM l₀ j₀) := by
    unfold mSum
    rw [← Fintype.sum_prod_type']
    refine (Finset.sum_bij (fun p _ => singleM p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · rintro ⟨l₀, j₀⟩ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨isPInj_singleM l₀ j₀, by rw [msupp_singleM, Finset.card_singleton]⟩
    · rintro ⟨l1, j1⟩ _ ⟨l2, j2⟩ _ he
      have h1 : singleM l1 j1 l1 = singleM l2 j2 l1 := congrFun he l1
      simp only [singleM, ↓reduceIte] at h1
      split_ifs at h1 with hll
      subst hll
      exact Prod.ext rfl (Option.some_injective _ h1)
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.1 hM.2
      have hsome : (M l₀).isSome := by
        have : l₀ ∈ msupp M := by rw [hl₀]; exact Finset.mem_singleton_self l₀
        exact mem_msupp.1 this
      obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.1 hsome
      refine ⟨(l₀, j₀), Finset.mem_univ _, ?_⟩
      funext l
      by_cases hl : l = l₀
      · subst hl; simp [singleM, hj₀]
      · simp only [singleM, hl, ↓reduceIte]
        have hnot : l ∉ msupp M := by rw [hl₀]; simp [hl]
        exact (Option.not_isSome_iff_eq_none.1 (by simpa [mem_msupp] using hnot)).symm
  have hRHS : ∑ M ∈ Fq, ∑ j₀ : Fin q, (q : ℂ) * ∑ l₀ : Fin s,
      (if M l₀ = some j₀ then mVal a w (singleM l₀ j₀) else 0) =
      (q : ℂ) * ((s - 1).descFactorial (q - 1) : ℂ) * mSum 1 a w := by
    have hpull : ∑ M ∈ Fq, ∑ j₀ : Fin q, (q : ℂ) * ∑ l₀ : Fin s,
        (if M l₀ = some j₀ then mVal a w (singleM l₀ j₀) else 0) =
        (q : ℂ) * ∑ M ∈ Fq, ∑ j₀ : Fin q, ∑ l₀ : Fin s,
        (if M l₀ = some j₀ then mVal a w (singleM l₀ j₀) else 0) := by
      simp_rw [← Finset.mul_sum]
    rw [hpull, mul_assoc]
    congr 1
    have hswap : ∑ M ∈ Fq, ∑ j₀ : Fin q, ∑ l₀ : Fin s,
        (if M l₀ = some j₀ then mVal a w (singleM l₀ j₀) else 0) =
        ∑ l₀ : Fin s, ∑ j₀ : Fin q, ∑ M ∈ Fq,
        (if M l₀ = some j₀ then mVal a w (singleM l₀ j₀) else 0) := by
      rw [Finset.sum_comm]
      have h1 : ∀ j₀ : Fin q, ∑ M ∈ Fq, ∑ l₀ : Fin s,
          (if M l₀ = some j₀ then mVal a w (singleM l₀ j₀) else 0) =
          ∑ l₀ : Fin s, ∑ M ∈ Fq,
          (if M l₀ = some j₀ then mVal a w (singleM l₀ j₀) else 0) := fun _ => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap, hmSum1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, hfiber l₀ j₀, nsmul_eq_mul]
  rw [hLHS, hRHS] at hsum_le
  -- Divide by `q * s.descFactorial q`
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hdesc_eq : s.descFactorial q = s * (s - 1).descFactorial (q - 1) := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact Nat.succ_descFactorial_succ s' q'
  have hdesc_pos : (0 : ℝ) < s.descFactorial q := by
    have : 0 < s.descFactorial q := by
      rw [Nat.descFactorial_pos]; omega
    exact_mod_cast this
  set fac : ℂ := ((((q : ℝ) * (s.descFactorial q : ℝ))⁻¹ : ℝ) : ℂ)
  have hfac_pos : (0 : ℂ) ≤ fac := Complex.zero_le_real.2 (by positivity)
  have hscaled := mul_le_mul_of_nonneg_left hsum_le hfac_pos
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hd0 : (s.descFactorial q : ℂ) ≠ 0 := by
    have : 0 < s.descFactorial q := by rw [Nat.descFactorial_pos]; omega
    exact_mod_cast this.ne'
  have hdm1 : ((s - 1).descFactorial (q - 1) : ℂ) ≠ 0 := by
    have : 0 < (s - 1).descFactorial (q - 1) := by rw [Nat.descFactorial_pos]; omega
    exact_mod_cast this.ne'
  have hdescC : (s.descFactorial q : ℂ) = (s : ℂ) * ((s - 1).descFactorial (q - 1) : ℂ) := by
    exact_mod_cast hdesc_eq
  have h1 : fac * ((q : ℂ) * mSum q a w) = mSum q a w / (s.descFactorial q : ℂ) := by
    simp only [fac]; push_cast; field_simp
  have h2 : fac * ((q : ℂ) * ((s - 1).descFactorial (q - 1) : ℂ) * mSum 1 a w) =
      mSum 1 a w / (s : ℂ) := by
    simp only [fac]; push_cast; rw [hdescC]; field_simp
  rwa [h1, h2] at hscaled

end TraceRankBound

section MatchingMoments

/-- `mPhi` splits additively across the `γ`-isotypic components of `a`. -/
theorem mPhi_eq_sum_centralProj {s q : ℕ} (a : (Fin s → Fin q) → ℂ)
    (w : (Fin q → Fin q) → ℂ) (hw : IsSymT w) (z : ℂ) :
    mPhi a w z = ∑ γ : Nat.Partition s, mPhi (centralProj (d := q) γ *ᵥ a) w z := by
  rw [mPhi_eq_sum_eigenW a w hw z]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [mPhi_eq_sum_eigenW (centralProj (d := q) γ *ᵥ a) w hw z, Finset.sum_eq_single γ]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    unfold eigenW
    set P := tensorAction (d := q) (blockLeftAlg (Nat.le_add_right s q) (centralIdempotent γ))
    set Q := tensorAction (d := q) (centralIdempotent ν)
    have hP : Pᴴ = P := tensorAction_blockLeftAlg_centralIdempotent_conjTranspose γ
    have hPP : P * P = P := by rw [← map_mul, ← map_mul, centralIdempotent_mul_self]
    have hPQ : P * Q = Q * P := by rw [← map_mul, ← map_mul, centralIdempotent_mul_comm]
    have hprod : prodT (centralProj (d := q) γ *ᵥ a) w = P *ᵥ prodT a w :=
      (tensorAction_blockLeftAlg_mulVec_prodT a w (centralIdempotent γ)).symm
    rw [hprod, map_mul]
    change star (prodT a w) ⬝ᵥ ((P * Q) *ᵥ prodT a w) =
      star (P *ᵥ prodT a w) ⬝ᵥ ((P * Q) *ᵥ (P *ᵥ prodT a w))
    rw [← star_dotProduct_mul_mul_mulVec _ _ hP]
    congr 2
    calc P * Q = P * Q * P := by rw [Matrix.mul_assoc, ← hPQ, ← Matrix.mul_assoc, hPP]
      _ = P * (P * Q) * P := by rw [← Matrix.mul_assoc P P Q, hPP]
  · intro γ' _ hne
    refine Finset.sum_eq_zero fun ν _ => ?_
    have h0 : tensorAction (d := q) (centralIdempotent γ') *ᵥ (centralProj (d := q) γ *ᵥ a) =
      0 := by
      rw [Matrix.mulVec_mulVec, centralProj, ← map_mul, centralIdempotent_mul_of_ne hne,
        map_zero, Matrix.zero_mulVec]
    rw [eigenW_eq_zero_of_proj _ w ν h0, mul_zero]
  · simp

private theorem prod_X_add_C_coeff {α : Type*} (f : α → ℂ) :
    ∀ S : Finset α,
      (∏ x ∈ S, (X + C (f x))).coeff S.card = 1 ∧
      (∀ m, S.card < m → (∏ x ∈ S, (X + C (f x))).coeff m = 0) ∧
      (1 ≤ S.card → (∏ x ∈ S, (X + C (f x))).coeff (S.card - 1) = ∑ x ∈ S, f x) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun m hm => by
      rw [Finset.prod_empty, Polynomial.coeff_one, ite_eq_right (by simp at hm; omega)],
      fun h => by simp at h⟩
  | insert a S ha ih =>
    obtain ⟨hlead, hhi, hsub⟩ := ih
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hstep : ∀ (p : Polynomial ℂ) (r : ℂ) (k : ℕ),
        ((X + C r) * p).coeff k = (if k = 0 then 0 else p.coeff (k - 1)) + r * p.coeff k := by
      intro p r k
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ k => simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep, ite_eq_right (Nat.succ_ne_zero S.card), Nat.add_sub_cancel, hlead,
        hhi (S.card + 1) (Nat.lt_succ_self _), mul_zero, add_zero]
    · intro m hm
      rw [hstep, ite_eq_right (by omega), hhi (m - 1) (by omega), hhi m (by omega), mul_zero,
        add_zero]
    · intro _
      simp only [Nat.add_sub_cancel, Finset.sum_insert ha]
      rw [hstep]
      cases hSc : S.card with
      | zero =>
        have hS : S = ∅ := Finset.card_eq_zero.1 hSc
        subst hS; simp
      | succ k =>
        rw [hSc] at hlead hsub
        rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
        have hsub' := hsub (Nat.succ_pos k)
        rw [Nat.add_sub_cancel] at hsub'
        rw [hsub', hlead, mul_one, add_comm]

/-- Hodge expansion of `mSum (n + 2) a w`: evaluating `mPhi` at `z = 1 - (n + 2)`. -/
theorem mSum_q_eq_eigenW {n s : ℕ} (a : (Fin s → Fin (n + 2)) → ℂ)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymT w) :
    mSum (n + 2) a w = (((n + 1).factorial : ℂ) ^ s)⁻¹ *
      ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        eigenW (dualTN a) w μ ν *
          (if ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card = n + 2
           then ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
             ((s : ℂ) - ((x.2 : ℂ) - x.1))
           else 0) := by
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero _)
  have hL : mPhi a w (1 - ((n + 2 : ℕ) : ℂ)) = mSum (n + 2) a w := by
    unfold mPhi mSum
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun M => (msupp M).card = n + 2)]
    have h0 : ∑ M ∈ (univ.filter fun M : Fin s → Option (Fin (n + 2)) => IsPInj M).filter
        (fun M => ¬ (msupp M).card = n + 2),
        (∏ i ∈ Ico (msupp M).card (n + 2), (1 - ((n + 2 : ℕ) : ℂ) + i)) * mVal a w M = 0 := by
      refine Finset.sum_eq_zero fun M hM => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      have hle : (msupp M).card ≤ n + 2 := card_msupp_le_q hM.1
      have hlt : (msupp M).card < n + 2 := lt_of_le_of_ne hle hM.2
      rw [Finset.prod_eq_zero (i := n + 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)]
      · simp
      · push_cast; ring
    rw [h0, add_zero, Finset.filter_filter]
    refine Finset.sum_congr rfl fun M hM => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    rw [hM.2, Finset.Ico_self, Finset.prod_empty, one_mul]
  rw [← hL]
  have hH : mPhi a w (1 - ((n + 2 : ℕ) : ℂ)) = c⁻¹ * ((-1) ^ (n + 2) * ∑ μ : Nat.Partition (s *
    (n + 1)),
      ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)
          (1 - (1 - ((n + 2 : ℕ) : ℂ)) - s - (n + 2)) * eigenW (dualTN a) w μ ν) := by
    rw [eq_inv_mul_iff_mul_eq₀ hc, ← mPhi_eq_sum_eigenW _ w hw]
    have h := mPhi_hodge a w hw (1 - ((n + 2 : ℕ) : ℂ))
    rw [Fintype.card_fin] at h
    rw [h]; congr 1
    exact (mPhi_relabel eB (dualT a) w _).symm
  rw [hH]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases hE : eigenW (dualTN a) w μ ν = 0
  · simp [hE]
  have hle : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν := by
    by_contra h; exact hE (eigenW_eq_zero_of_not_le _ w h)
  have hcard : ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card =
    n + 2 := by
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hle)]
    have h1 := YoungDiagram.card_ofPartition ν
    have h2 := YoungDiagram.card_ofPartition μ
    simp only [YoungDiagram.card] at h1 h2; omega
  rw [ite_eq_left hcard]
  unfold skewContentProd
  have hpow : (-1 : ℂ) ^ (n + 2) =
      ∏ _x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells, (-1 : ℂ) := by
    rw [Finset.prod_const, hcard]
  have hneg : ((-1 : ℂ) ^ (n + 2)) * ∏ x ∈ (YoungDiagram.ofPartition ν).cells \
    (YoungDiagram.ofPartition μ).cells,
      (1 - (1 - ((n + 2 : ℕ) : ℂ)) - s - (n + 2) + ((x.2 : ℂ) - x.1)) =
      ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
        ((s : ℂ) - ((x.2 : ℂ) - x.1)) := by
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => by push_cast; ring
  calc (-1 : ℂ) ^ (n + 2) *
        ((∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
          (1 - (1 - ((n + 2 : ℕ) : ℂ)) - s - (n + 2) + ((x.2 : ℂ) - x.1))) *
            eigenW (dualTN a) w μ ν)
      = ((-1 : ℂ) ^ (n + 2) *
          ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
            (1 - (1 - ((n + 2 : ℕ) : ℂ)) - s - (n + 2) + ((x.2 : ℂ) - x.1))) *
              eigenW (dualTN a) w μ ν := by ring
    _ = eigenW (dualTN a) w μ ν *
        ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
          ((s : ℂ) - ((x.2 : ℂ) - x.1)) := by rw [hneg, mul_comm]

/-- Hodge expansion of `mSum 1 a w`, obtained by equating the `z^{n+2}` and `z^{n+1}` coefficients
of the polynomial identity `mPhi a w z = c⁻¹ (-1)^{n+2} Φ_{1-z-s-(n+2)}(dualTN a, w)`. -/
theorem mSum_one_eq_eigenW {n s : ℕ} (a : (Fin s → Fin (n + 2)) → ℂ)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymT w) :
    mSum 1 a w = (((n + 1).factorial : ℂ) ^ s)⁻¹ *
      ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        eigenW (dualTN a) w μ ν *
          (if ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card = n + 2
           then (∑ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
             ((s : ℂ) + (n + 2 : ℕ) - 1 - ((x.2 : ℂ) - x.1))) - ∑ i ∈ range (n + 2), (i : ℂ)
           else 0) := by
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero _)
  let pL : Polynomial ℂ :=
    ∑ M ∈ univ.filter (fun M : Fin s → Option (Fin (n + 2)) => IsPInj M),
      C (mVal a w M) * ∏ i ∈ Ico (msupp M).card (n + 2), (X + C (i : ℂ))
  let pR : Polynomial ℂ :=
    C c⁻¹ * ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
      if ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card = n + 2
      then C (eigenW (dualTN a) w μ ν) *
        ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
          (X + C ((s : ℂ) + (n + 2 : ℕ) - 1 - ((x.2 : ℂ) - x.1)))
      else 0
  have heval : ∀ z : ℂ, pL.eval z = pR.eval z := by
    intro z
    have hL : pL.eval z = mPhi a w z := by
      simp only [pL, mPhi, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
      exact Finset.sum_congr rfl fun M _ => mul_comm _ _
    have hR : pR.eval z = mPhi a w z := by
      have hH : mPhi a w z = c⁻¹ * ((-1) ^ (n + 2) * ∑ μ : Nat.Partition (s * (n + 1)),
          ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
            skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)
              (1 - z - s - (n + 2)) * eigenW (dualTN a) w μ ν) := by
        rw [eq_inv_mul_iff_mul_eq₀ hc, ← mPhi_eq_sum_eigenW _ w hw]
        have h := mPhi_hodge a w hw z
        rw [Fintype.card_fin] at h
        rw [h]; congr 1
        exact (mPhi_relabel eB (dualT a) w _).symm
      rw [hH]
      simp only [pR, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      by_cases hE : eigenW (dualTN a) w μ ν = 0
      · split_ifs <;> simp [hE]
      have hle : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν := by
        by_contra h; exact hE (eigenW_eq_zero_of_not_le _ w h)
      have hcard : ((YoungDiagram.ofPartition ν).cells \
        (YoungDiagram.ofPartition μ).cells).card = n + 2 := by
        rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hle)]
        have h1 := YoungDiagram.card_ofPartition ν
        have h2 := YoungDiagram.card_ofPartition μ
        simp only [YoungDiagram.card] at h1 h2; omega
      rw [ite_eq_left hcard, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      unfold skewContentProd
      have hpow : (-1 : ℂ) ^ (n + 2) =
          ∏ _x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
            (-1 : ℂ) := by
        rw [Finset.prod_const, hcard]
      have hneg : ((-1 : ℂ) ^ (n + 2)) *
          ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
            (1 - z - s - (n + 2) + ((x.2 : ℂ) - x.1)) =
          ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
            (z + ((s : ℂ) + (n + 2 : ℕ) - 1 - ((x.2 : ℂ) - x.1))) := by
        rw [hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => by push_cast; ring
      calc eigenW (dualTN a) w μ ν *
            ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
              (z + ((s : ℂ) + (n + 2 : ℕ) - 1 - ((x.2 : ℂ) - x.1)))
          = eigenW (dualTN a) w μ ν *
            ((-1 : ℂ) ^ (n + 2) *
              ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
                (1 - z - s - (n + 2) + ((x.2 : ℂ) - x.1))) := by rw [← hneg]
        _ = (-1 : ℂ) ^ (n + 2) *
            ((∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
              (1 - z - s - (n + 2) + ((x.2 : ℂ) - x.1))) * eigenW (dualTN a) w μ ν) := by ring
    rw [hL, hR]
  have hpoly : pL = pR := Polynomial.funext heval
  have hq_coeff := congrArg (fun p : Polynomial ℂ => p.coeff (n + 2)) hpoly
  have hq1_coeff := congrArg (fun p : Polynomial ℂ => p.coeff (n + 1)) hpoly
  -- Compute coefficients of `pL`
  have hpLq : pL.coeff (n + 2) = mSum 0 a w := by
    simp only [pL, mSum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun M => (msupp M).card = 0)]
    have h0 : ∑ M ∈ (univ.filter fun M : Fin s → Option (Fin (n + 2)) => IsPInj M).filter
        (fun M => ¬ (msupp M).card = 0),
        mVal a w M * (∏ i ∈ Ico (msupp M).card (n + 2), (X + C (i : ℂ))).coeff (n + 2) = 0 := by
      refine Finset.sum_eq_zero fun M hM => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      have hcIco : (Ico (msupp M).card (n + 2)).card < n + 2 := by
        rw [Nat.card_Ico]; omega
      rw [(prod_X_add_C_coeff (fun i : ℕ => (i : ℂ)) _).2.1 (n + 2) hcIco, mul_zero]
    rw [h0, add_zero, Finset.filter_filter]
    refine Finset.sum_congr rfl fun M hM => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    have hcIco : (Ico (msupp M).card (n + 2)).card = n + 2 := by rw [Nat.card_Ico, hM.2,
      Nat.sub_zero]
    have hlead := (prod_X_add_C_coeff (fun i : ℕ => (i : ℂ)) (Ico (msupp M).card (n + 2))).1
    rw [hcIco] at hlead
    rw [hlead, mul_one]
  have hpLq1 : pL.coeff (n + 1) = (∑ i ∈ range (n + 2), (i : ℂ)) * mSum 0 a w + mSum 1 a w := by
    simp only [pL, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun M => (msupp M).card = 0)]
    rw [← Finset.sum_filter_add_sum_filter_not
      ((univ.filter fun M : Fin s → Option (Fin (n + 2)) => IsPInj M).filter (fun M => ¬
        (msupp M).card = 0))
      (fun M => (msupp M).card = 1)]
    have h2 : ∑ M ∈ ((univ.filter fun M : Fin s → Option (Fin (n + 2)) => IsPInj M).filter
        (fun M => ¬ (msupp M).card = 0)).filter (fun M => ¬ (msupp M).card = 1),
        mVal a w M * (∏ i ∈ Ico (msupp M).card (n + 2), (X + C (i : ℂ))).coeff (n + 1) = 0 := by
      refine Finset.sum_eq_zero fun M hM => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      have hcIco : (Ico (msupp M).card (n + 2)).card < n + 1 := by
        rw [Nat.card_Ico]; omega
      rw [(prod_X_add_C_coeff (fun i : ℕ => (i : ℂ)) _).2.1 (n + 1) hcIco, mul_zero]
    rw [h2, add_zero, Finset.filter_filter, Finset.filter_filter, Finset.filter_filter]
    congr 1
    · rw [mSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M hM => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      have hcIco : (Ico (msupp M).card (n + 2)).card = n + 2 := by rw [Nat.card_Ico, hM.2,
        Nat.sub_zero]
      have hsub := (prod_X_add_C_coeff (fun i : ℕ => (i : ℂ)) (Ico (msupp M).card (n + 2))).2.2
        (by rw [hcIco]; omega)
      rw [hcIco] at hsub
      change (∏ i ∈ Ico (msupp M).card (n + 2), (X + C (i : ℂ))).coeff (n + 1) = _ at hsub
      rw [hsub, hM.2, Nat.Ico_zero_eq_range, mul_comm]
    · unfold mSum
      have hfilt : (univ.filter fun M : Fin s → Option (Fin (n + 2)) =>
          IsPInj M ∧ ¬ (msupp M).card = 0 ∧ (msupp M).card = 1) =
          univ.filter fun M : Fin s → Option (Fin (n + 2)) => IsPInj M ∧ (msupp M).card = 1 := by
        ext M
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, by omega, h3⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun M hM => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      have hcIco : (Ico (msupp M).card (n + 2)).card = n + 1 := by rw [Nat.card_Ico, hM.2]; omega
      have hlead := (prod_X_add_C_coeff (fun i : ℕ => (i : ℂ)) (Ico (msupp M).card (n + 2))).1
      rw [hcIco] at hlead
      rw [hlead, mul_one]
  -- Compute coefficients of `pR`
  have hpRq : pR.coeff (n + 2) = c⁻¹ * ∑ μ : Nat.Partition (s * (n + 1)),
      ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        eigenW (dualTN a) w μ ν *
          if ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card = n + 2
          then 1 else 0 := by
    simp only [pR, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    refine congrArg (c⁻¹ * ·) (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_)
    split_ifs with hcard
    · rw [Polynomial.coeff_C_mul]
      have hlead := (prod_X_add_C_coeff
        (fun x : ℕ × ℕ => ((s : ℂ) + (n + 2 : ℕ) - 1 - ((x.2 : ℂ) - x.1)))
        ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells)).1
      rw [hcard] at hlead
      rw [hlead]
    · simp
  have hpRq1 : pR.coeff (n + 1) = c⁻¹ * ∑ μ : Nat.Partition (s * (n + 1)),
      ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        eigenW (dualTN a) w μ ν *
          if ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card = n + 2
          then ∑ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
            ((s : ℂ) + (n + 2 : ℕ) - 1 - ((x.2 : ℂ) - x.1))
          else 0 := by
    simp only [pR, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    refine congrArg (c⁻¹ * ·) (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_)
    split_ifs with hcard
    · rw [Polynomial.coeff_C_mul]
      have hsub := (prod_X_add_C_coeff
        (fun x : ℕ × ℕ => ((s : ℂ) + (n + 2 : ℕ) - 1 - ((x.2 : ℂ) - x.1)))
        ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells)).2.2
        (by rw [hcard]; omega)
      rw [hcard] at hsub
      change (∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
        (X + C ((s : ℂ) + (n + 2 : ℕ) - 1 - ((x.2 : ℂ) - x.1)))).coeff (n + 1) = _ at hsub
      rw [hsub]
    · simp
  rw [hpLq, hpRq] at hq_coeff
  rw [hpLq1, hpRq1] at hq1_coeff
  -- Subtract `(∑ i ∈ range (n + 2), i) * hq_coeff` from `hq1_coeff`
  have hdiff : mSum 1 a w = pR.coeff (n + 1) - (∑ i ∈ range (n + 2), (i : ℂ)) * pR.coeff (n +
    2) := by
    rw [hpRq, hpRq1]
    linear_combination hq1_coeff - (∑ i ∈ range (n + 2), (i : ℂ)) * hq_coeff
  rw [hdiff, hpRq, hpRq1, mul_left_comm (∑ i ∈ range (n + 2), (i : ℂ)), ← mul_sub,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine congrArg (c⁻¹ * ·) (Finset.sum_congr rfl fun μ _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> ring

end MatchingMoments

section ExceptionalStrips

/-- The four failing restricted types at `r = 6`: `(8), (8, 1), (8, 2)` at `q = 8`, and `(10)`
at `q = 10`. -/
def IsBadShape (q : ℕ) (G : YoungDiagram) : Prop :=
  (q = 8 ∧ G.rowLen 0 = 8 ∧ G.rowLen 1 ≤ 2 ∧ G.rowLen 2 = 0) ∨
  (q = 10 ∧ G.rowLen 0 = 10 ∧ G.rowLen 1 = 0)

/-- The three minimal passing full-strip shapes `(8, 3)`, `(8, 1, 1)`, and `(10, 1)`. -/
private theorem minimal_passing_8_3 :
    (∏ y ∈ range 8, (if y < 3 then 6 + y else 7 + y)) * (∏ k ∈ range 8, (6 + k)) ≤
      (∏ y ∈ range 8, (14 + (if y < 3 then 6 + y else 7 + y))) * (8 : ℕ).factorial := by
  decide

private theorem minimal_passing_8_1_1 :
    (∏ y ∈ range 8, (if y = 0 then 5 else 7 + y)) * (∏ k ∈ range 8, (6 + k)) ≤
      (∏ y ∈ range 8, (14 + (if y = 0 then 5 else 7 + y))) * (8 : ℕ).factorial := by
  decide

private theorem minimal_passing_10_1 :
    (∏ y ∈ range 10, (if y = 0 then 8 else 9 + y)) * (∏ k ∈ range 10, (6 + k)) ≤
      (∏ y ∈ range 10, (16 + (if y = 0 then 8 else 9 + y))) * (10 : ℕ).factorial := by
  decide

/-- Helper: `∏_{x ∈ S1} d(x) / (6 + q + d(x)) ≤ ∏_{t < q} u(t) / (6 + q + u(t))` when `y` maps
`S1` bijectively onto `range q` and `1 ≤ d(x) ≤ u(y x)`. -/
private theorem prod_ratio_le_of_upper {q : ℕ} (S1 : Finset (ℕ × ℕ)) (d : ℕ × ℕ → ℝ)
    (y : ℕ × ℕ → ℕ) (u : ℕ → ℕ) (hd1 : ∀ x ∈ S1, 1 ≤ d x) (hdu : ∀ x ∈ S1, d x ≤ (u (y x) : ℝ))
    (hyinj : Set.InjOn y S1) (hyimg : S1.image y = range q) :
    ∏ x ∈ S1, d x / ((6 : ℝ) + q + d x) ≤
      ∏ t ∈ range q, (u t : ℝ) / ((6 : ℝ) + q + (u t : ℝ)) := by
  set φ : ℝ → ℝ := fun t => t / ((6 : ℝ) + q + t)
  have hφmono : ∀ t v : ℝ, 0 ≤ t → t ≤ v → φ t ≤ φ v := by
    intro t v ht htv
    simp only [φ]
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have hφ0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t := fun t ht => by simp only [φ]; positivity
  calc ∏ x ∈ S1, φ (d x)
      ≤ ∏ x ∈ S1, φ (u (y x) : ℝ) :=
        Finset.prod_le_prod₀ (fun x hx => hφ0 _ (by linarith [hd1 x hx]))
          (fun x hx => hφmono _ _ (by linarith [hd1 x hx]) (hdu x hx))
    _ = ∏ t ∈ S1.image y, φ (u t : ℝ) :=
        (Finset.prod_image (f := fun t : ℕ => φ (u t : ℝ)) hyinj).symm
    _ = ∏ t ∈ range q, φ (u t : ℝ) := by rw [hyimg]

/-- Helper: passing a full-strip inequality from a natural-number upper bound `u`. -/
private theorem full_strip_ineq_of_upper {q : ℕ} (S1 : Finset (ℕ × ℕ)) (d : ℕ × ℕ → ℝ)
    (y : ℕ × ℕ → ℕ) (u : ℕ → ℕ) (hd1 : ∀ x ∈ S1, 1 ≤ d x) (hdu : ∀ x ∈ S1, d x ≤ (u (y x) : ℝ))
    (hyinj : Set.InjOn y S1) (hyimg : S1.image y = range q)
    (hnat : (∏ t ∈ range q, u t) * (∏ k ∈ range q, (6 + k)) ≤
      (∏ t ∈ range q, (6 + q + u t)) * q.factorial) :
    (∏ x ∈ S1, d x) * (∏ k ∈ range q, ((6 : ℝ) + k)) ≤
      (∏ x ∈ S1, ((6 : ℝ) + q + d x)) * (q.factorial : ℝ) := by
  have hratio := prod_ratio_le_of_upper S1 d y u hd1 hdu hyinj hyimg
  have hden_pos : (0 : ℝ) < ∏ t ∈ range q, ((6 : ℝ) + q + (u t : ℝ)) :=
    Finset.prod_pos fun t _ => by positivity
  have hnatR : (∏ t ∈ range q, (u t : ℝ)) * (∏ k ∈ range q, ((6 : ℝ) + k)) ≤
      (∏ t ∈ range q, ((6 : ℝ) + q + (u t : ℝ))) * (q.factorial : ℝ) := by
    have h : (((∏ t ∈ range q, u t) * (∏ k ∈ range q, (6 + k)) : ℕ) : ℝ) ≤
        (((∏ t ∈ range q, (6 + q + u t)) * q.factorial : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h
    exact h
  have hu_le : (∏ t ∈ range q, (u t : ℝ) / ((6 : ℝ) + q + (u t : ℝ))) *
      (∏ k ∈ range q, ((6 : ℝ) + k)) ≤ (q.factorial : ℝ) := by
    rw [Finset.prod_div_distrib, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith
  have hd_split : ∏ x ∈ S1, d x =
      (∏ x ∈ S1, d x / ((6 : ℝ) + q + d x)) * ∏ x ∈ S1, ((6 : ℝ) + q + d x) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x hx => by have := hd1 x hx; field_simp
  have hPd : 0 ≤ ∏ x ∈ S1, ((6 : ℝ) + q + d x) :=
    Finset.prod_nonneg fun x hx => by linarith [hd1 x hx]
  have hRk : 0 ≤ ∏ k ∈ range q, ((6 : ℝ) + k) := Finset.prod_nonneg fun k _ => by positivity
  rw [hd_split]
  calc (∏ x ∈ S1, d x / ((6 : ℝ) + q + d x)) * (∏ x ∈ S1, ((6 : ℝ) + q + d x)) *
        (∏ k ∈ range q, ((6 : ℝ) + k))
      = (∏ x ∈ S1, ((6 : ℝ) + q + d x)) *
        ((∏ x ∈ S1, d x / ((6 : ℝ) + q + d x)) * (∏ k ∈ range q, ((6 : ℝ) + k))) := by ring
    _ ≤ (∏ x ∈ S1, ((6 : ℝ) + q + d x)) *
        ((∏ t ∈ range q, (u t : ℝ) / ((6 : ℝ) + q + (u t : ℝ))) * (∏ k ∈ range q, ((6 : ℝ) +
          k))) := by
        gcongr
    _ ≤ (∏ x ∈ S1, ((6 : ℝ) + q + d x)) * (q.factorial : ℝ) := by gcongr

private theorem full_horizontal_strip_bound {q s : ℕ} (hq : q = 8 ∨ q = 10)
    (G : YoungDiagram) (hGcol : G.colLen 0 ≤ 6) (hGrow : G.rowLen 0 ≤ q)
    (hnot : ¬ IsBadShape q G) {μ ν : YoungDiagram} {S S1 : Finset (ℕ × ℕ)}
    (hhor : ∀ i, ν.rowLen (i + 1) ≤ μ.rowLen i)
    (hμrow : ∀ i < q, μ.rowLen i = s - G.rowLen (q - 1 - i))
    (hmem : ∀ x : ℕ × ℕ, x ∈ S ↔ x.2 < ν.rowLen x.1 ∧ μ.rowLen x.1 ≤ x.2)
    (hS1 : ∀ x ∈ S1, 1 ≤ x.1 ∧ x.1 < q ∧ x.2 < s ∧ s - q ≤ x.2)
    (hi_eq : S1.card = q) :
    let d := fun x : ℕ × ℕ => (s : ℝ) - 1 - x.2 + x.1
    let y := fun x : ℕ × ℕ => s - 1 - x.2
    (∀ x ∈ S1, 1 ≤ d x) → (∀ x ∈ S1, y x < q) → Set.InjOn y S1 →
    (∀ x ∈ S1, x ∈ S) →
      (∏ x ∈ S1, d x) * ∏ k ∈ range q, ((6 : ℝ) + k) ≤
        (∏ x ∈ S1, ((6 : ℝ) + q + d x)) * (q.factorial : ℝ) := by
  intro d y hd1 hyq hyinj hsubset
  have hyimg : S1.image y = range q := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_range.2 (hyq x hx)
    · rw [Finset.card_image_of_injOn hyinj, Finset.card_range]; exact hi_eq.ge
  -- Exact column bound: `x.1 ≤ q - G.colLen (y x)` and `1 ≤ G.colLen (y x)` for all `x ∈ S1`
  have hx_col : ∀ x ∈ S1, x.1 ≤ q - G.colLen (y x) ∧ 1 ≤ G.colLen (y x) := by
    intro x hx
    have hxS := hsubset x hx
    obtain ⟨hxν, hxμ⟩ := (hmem x).1 hxS
    obtain ⟨h1, h2, h3, -⟩ := hS1 x hx
    -- Lower bound `1 ≤ G.colLen (y x)`:
    have hlt_row : y x < G.rowLen (q - 1 - x.1) := by
      rw [hμrow x.1 h2] at hxμ
      simp only [y]; omega
    have hmemG : (q - 1 - x.1, y x) ∈ G := (YoungDiagram.mem_iff_lt_rowLen).2 hlt_row
    have hcol_gt : q - 1 - x.1 < G.colLen (y x) := (YoungDiagram.mem_iff_lt_colLen).1 hmemG
    -- Upper bound `x.1 ≤ q - G.colLen (y x)`:
    obtain ⟨k, hk⟩ : ∃ k, x.1 = k + 1 := ⟨x.1 - 1, by omega⟩
    have hxν' : x.2 < μ.rowLen k := lt_of_lt_of_le (hk ▸ hxν) (hhor k)
    rw [hμrow k (by omega)] at hxν'
    have hge_row : G.rowLen (q - 1 - k) ≤ y x := by simp only [y]; omega
    have hnotG : (q - 1 - k, y x) ∉ G := by
      rw [YoungDiagram.mem_iff_lt_rowLen]; omega
    have hcol_le : G.colLen (y x) ≤ q - 1 - k := by
      by_contra hc
      exact hnotG ((YoungDiagram.mem_iff_lt_colLen).2 (by omega))
    exact ⟨by omega, by omega⟩
  have hd_col : ∀ x ∈ S1, d x ≤ ((q + y x - G.colLen (y x) : ℕ) : ℝ) := by
    intro x hx
    obtain ⟨-, -, h3, -⟩ := hS1 x hx
    obtain ⟨hxle, _⟩ := hx_col x hx
    have hcol_le_q : G.colLen (y x) ≤ q := by
      have := G.colLen_anti 0 (y x) (Nat.zero_le _); omega
    simp only [d, y] at hxle hcol_le_q ⊢
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hx1 : (x.1 : ℝ) ≤ (q : ℝ) - G.colLen (s - 1 - x.2) := by
      have : (x.1 : ℝ) ≤ ((q - G.colLen (s - 1 - x.2) : ℕ) : ℝ) := by exact_mod_cast hxle
      rwa [Nat.cast_sub hcol_le_q] at this
    push_cast; linarith
  -- Deduce `G.rowLen 0 = q` from `q - 1 ∈ S1.image y`
  have hG0_eq : G.rowLen 0 = q := by
    have hmem_last : q - 1 ∈ S1.image y := by rw [hyimg]; exact Finset.mem_range.2 (by omega)
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hmem_last
    have h1 := (hx_col x hx).2
    rw [hxy] at h1
    have hcell : (0, q - 1) ∈ G := (YoungDiagram.mem_iff_lt_colLen).2 (by omega)
    have hlt : q - 1 < G.rowLen 0 := (YoungDiagram.mem_iff_lt_rowLen).1 hcell
    omega
  -- Case split on `q = 8` vs `q = 10` and apply the minimal passing shapes
  rcases hq with rfl | rfl
  · have hcase : 3 ≤ G.rowLen 1 ∨ 1 ≤ G.rowLen 2 := by
      by_contra hc
      push Not at hc
      exact hnot (Or.inl ⟨rfl, hG0_eq, by omega, by omega⟩)
    rcases hcase with hrow1 | hrow2
    · -- `G ≥ (8, 3)`
      refine full_strip_ineq_of_upper S1 d y (fun t => if t < 3 then 6 + t else 7 + t)
        hd1 (fun x hx => (hd_col x hx).trans (by
          have hc1 := (hx_col x hx).2
          exact_mod_cast (show 8 + y x - G.colLen (y x) ≤ if y x < 3 then 6 + y x else 7 + y x by
            split_ifs with h3
            · have hcell : (1, y x) ∈ G := (YoungDiagram.mem_iff_lt_rowLen).2 (by omega)
              have hc2 : 2 ≤ G.colLen (y x) := (YoungDiagram.mem_iff_lt_colLen).1 hcell
              omega
            · omega)))
        hyinj hyimg minimal_passing_8_3
    · -- `G ≥ (8, 1, 1)`
      refine full_strip_ineq_of_upper S1 d y (fun t => if t = 0 then 5 else 7 + t)
        hd1 (fun x hx => (hd_col x hx).trans (by
          have hc1 := (hx_col x hx).2
          exact_mod_cast (show 8 + y x - G.colLen (y x) ≤ if y x = 0 then 5 else 7 + y x by
            split_ifs with h0
            · have hcell : (2, 0) ∈ G := (YoungDiagram.mem_iff_lt_rowLen).2 (by omega)
              have hc3 : 3 ≤ G.colLen 0 := (YoungDiagram.mem_iff_lt_colLen).1 hcell
              rw [h0]; omega
            · omega)))
        hyinj hyimg minimal_passing_8_1_1
  · -- `q = 10`, `G ≥ (10, 1)`
    have hrow1 : 1 ≤ G.rowLen 1 := by
      by_contra hc
      exact hnot (Or.inr ⟨rfl, hG0_eq, by omega⟩)
    refine full_strip_ineq_of_upper S1 d y (fun t => if t = 0 then 8 else 9 + t)
      hd1 (fun x hx => (hd_col x hx).trans (by
        have hc1 := (hx_col x hx).2
        exact_mod_cast (show 10 + y x - G.colLen (y x) ≤ if y x = 0 then 8 else 9 + y x by
          split_ifs with h0
          · have hcell : (1, 0) ∈ G := (YoungDiagram.mem_iff_lt_rowLen).2 (by omega)
            have hc2 : 2 ≤ G.colLen 0 := (YoungDiagram.mem_iff_lt_colLen).1 hcell
            rw [h0]; omega
          · omega)))
      hyinj hyimg minimal_passing_10_1

private theorem prod_rhoB_six_of_even_lt {q i : ℕ} (hq : q = 8 ∨ q = 10)
    (heven : Even i) (hi_lt : i < q) : ∏ k ∈ range i, rhoB 6 q q k ≤ 1 := by
  have hq2 : 2 ≤ q := by omega
  have hi_le : i ≤ q - 2 := by
    obtain ⟨k, hk⟩ := heven
    rcases hq with rfl | rfl <;> omega
  have hrho_K0 : ∏ k ∈ range (q - 2), rhoB 6 q q k ≤ 1 := by
    rcases hq with rfl | rfl
    · exact prod_rhoB_six_8_6
    · exact prod_rhoB_six_10_8
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · rw [hi0]; simp
  have hposq : ∀ j, j < q → 0 < rhoB 6 q q j := fun j hj => rhoB_pos (by omega) hq2 le_rfl hj
  by_cases hlast : rhoB 6 q q (i - 1) ≤ 1
  · refine Finset.prod_le_one₀ (fun j hj => (hposq j (by
      have := Finset.mem_range.1 hj; omega)).le) (fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    exact (rhoB_self_mono (by omega) hq2 (by omega : j ≤ i - 1) (by omega)).trans hlast
  · replace hlast := not_le.1 hlast
    rw [← Finset.prod_range_mul_prod_Ico _ hi_le] at hrho_K0
    have hIco : 1 ≤ ∏ j ∈ Finset.Ico i (q - 2), rhoB 6 q q j := by
      have h := Finset.prod_le_prod₀ (s := Finset.Ico i (q - 2)) (f := fun _ => (1 : ℝ))
        (g := fun j => rhoB 6 q q j) (fun _ _ => zero_le_one) (fun j hj => by
          have hj := Finset.mem_Ico.1 hj
          exact (hlast.trans_le (rhoB_self_mono (by omega) hq2 (by omega) (by omega))).le)
      simpa using h
    have hP0 : 0 ≤ ∏ j ∈ range i, rhoB 6 q q j := Finset.prod_nonneg fun j hj =>
      (hposq j (by have := Finset.mem_range.1 hj; omega)).le
    nlinarith

/-- **Non-bad shapes at `r = 6, q ∈ {8, 10}`**: every shape `G ⊆ (q^6)` other than the
four bad shapes passes the original mixed-Pieri strip inequality. -/
theorem strip_ineq_of_not_bad {q s : ℕ} (hq : q = 8 ∨ q = 10)
    (G : YoungDiagram) (hGcol : G.colLen 0 ≤ 6) (hGrow : G.rowLen 0 ≤ q)
    (hnot : ¬ IsBadShape q G) (ν : YoungDiagram)
    (hh : IsHorizStripOver (compDiag G s q) ν)
    (hcard : (ν.cells \ (compDiag G s q).cells).card = q) (hνcol : ν.colLen 0 ≤ q) :
    (∏ x ∈ ν.cells \ (compDiag G s q).cells, (1 - (s : ℝ) + ((x.2 : ℝ) - x.1))) *
        ∏ k ∈ range q, ((6 : ℝ) + k) ≤
      (∏ x ∈ ν.cells \ (compDiag G s q).cells, ((6 : ℝ) + s + q - 1 - ((x.2 : ℝ) - x.1))) *
        (q.factorial : ℝ) := by
  have hq2 : 2 ≤ q := by omega
  have hq7 : 7 ≤ q := by omega
  set μ := compDiag G s q with hμdef
  set S := ν.cells \ μ.cells with hSdef
  obtain ⟨hle, hhor⟩ := (isHorizStripOver_iff_rowLen μ ν).1 hh
  have hμrow : ∀ i, i < q → μ.rowLen i = s - G.rowLen (q - 1 - i) := by
    intro i hi; rw [compDiag_rowLen, compRows, ite_eq_left hi]
  have hG0 : G.rowLen (q - 1) = 0 := (YoungAux.rowLen_eq_zero_iff G _).2 (by omega)
  have hμ0 : μ.rowLen 0 = s := by rw [hμrow 0 (by omega), Nat.sub_zero, hG0, Nat.sub_zero]
  have hμlow : ∀ i, i < q → s - q ≤ μ.rowLen i := by
    intro i hi
    rw [hμrow i hi]
    have := G.rowLen_anti 0 (q - 1 - i) (Nat.zero_le _)
    omega
  have hmem : ∀ x : ℕ × ℕ, x ∈ S ↔ x.2 < ν.rowLen x.1 ∧ μ.rowLen x.1 ≤ x.2 := by
    intro x
    rw [hSdef, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt]
  set m := ν.rowLen 0 - s
  have hS0 : S.filter (fun x => x.1 = 0) = (range m).image (fun k => ((0 : ℕ), s + k)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, hmem, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      rw [hμ0] at h2
      exact ⟨j - s, by omega, rfl, by omega⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      refine ⟨⟨by omega, by rw [hμ0]; omega⟩, rfl⟩
  set S1 := S.filter (fun x => ¬ x.1 = 0)
  have hS1 : ∀ x ∈ S1, 1 ≤ x.1 ∧ x.1 < q ∧ x.2 < s ∧ s - q ≤ x.2 := by
    intro x hx
    simp only [S1, Finset.mem_filter, hmem] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have hi : x.1 < q := by
      by_contra hc
      have : ν.rowLen x.1 = 0 := (YoungAux.rowLen_eq_zero_iff ν _).2 (by omega)
      omega
    obtain ⟨i, hi'⟩ : ∃ i, x.1 = i + 1 := ⟨x.1 - 1, by omega⟩
    have h4 := hhor i
    rw [← hi'] at h4
    have h5 : μ.rowLen i ≤ s := by
      have := μ.rowLen_anti 0 i (Nat.zero_le _); rw [hμ0] at this; exact this
    exact ⟨by omega, hi, by omega, (hμlow x.1 hi).trans h2⟩
  have hcard0 : (S.filter (fun x => x.1 = 0)).card = m := by
    rw [hS0, Finset.card_image_of_injective _ (fun k k' h => by simpa using h), Finset.card_range]
  have hcardsplit : m + S1.card = q := by
    rw [← hcard0, Finset.card_filter_add_card_filter_not, hcard]
  set i := S1.card
  set d : ℕ × ℕ → ℝ := fun x => (s : ℝ) - 1 - x.2 + x.1
  have hd1 : ∀ x ∈ S1, 1 ≤ d x := by
    intro x hx
    obtain ⟨h1, -, h3, -⟩ := hS1 x hx
    have : (x.2 : ℝ) + 1 ≤ s := by exact_mod_cast h3
    have : (1 : ℝ) ≤ x.1 := by exact_mod_cast h1
    simp only [d]; linarith
  set y : ℕ × ℕ → ℕ := fun x => s - 1 - x.2
  have hyq : ∀ x ∈ S1, y x < q := by
    intro x hx; obtain ⟨-, -, h3, h4⟩ := hS1 x hx; simp only [y]; omega
  have hdy : ∀ x ∈ S1, d x ≤ (q : ℝ) - 1 + y x := by
    intro x hx
    obtain ⟨-, h2, h3, -⟩ := hS1 x hx
    simp only [d, y]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have : (x.1 : ℝ) + 1 ≤ q := by exact_mod_cast h2
    push_cast; linarith
  have hyinj : Set.InjOn y S1 := by
    intro x hx x' hx' he
    have h1 := hS1 x hx
    have h2 := hS1 x' hx'
    simp only [y] at he
    have hcol : x.2 = x'.2 := by omega
    exact hh.2 x (Finset.mem_filter.1 hx).1 x' (Finset.mem_filter.1 hx').1 hcol
  -- Split the products into row 0 and lower rows `S1`
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => x.1 = 0),
    ← Finset.prod_filter_mul_prod_filter_not S (fun x => x.1 = 0), hS0,
    Finset.prod_image (fun k _ k' _ h => by simpa using h),
    Finset.prod_image (fun k _ k' _ h => by simpa using h)]
  have hB1 : ∏ x ∈ S1, (1 - (s : ℝ) + ((x.2 : ℝ) - x.1)) = (-1) ^ i * ∏ x ∈ S1, d x := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => by simp only [d]; ring
  have hA1 : ∏ x ∈ S1, ((6 : ℝ) + s + q - 1 - ((x.2 : ℝ) - x.1)) = ∏ x ∈ S1, ((6 : ℝ) + q + d x) :=
    Finset.prod_congr rfl fun x _ => by simp only [d]; ring
  have hB0 : ∏ k ∈ range m, (1 - (s : ℝ) + ((((0 : ℕ), s + k).2 : ℝ) - (((0 : ℕ), s + k).1 : ℝ))) =
      ∏ k ∈ range m, ((k : ℝ) + 1) :=
    Finset.prod_congr rfl fun k _ => by push_cast; ring
  have hA0 : ∏ k ∈ range m, ((6 : ℝ) + s + q - 1 - ((((0 : ℕ), s + k).2 : ℝ) - (((0 : ℕ), s +
    k).1 : ℝ))) =
      ∏ k ∈ range m, ((6 : ℝ) + i + (m - 1 - k : ℕ)) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have : (m : ℝ) + i = q := by exact_mod_cast hcardsplit
    push_cast; linarith
  rw [hB1, hA1, hB0, hA0, Finset.prod_range_reflect (fun k => (6 : ℝ) + i + k) m]
  have hiq : i ≤ q := by omega
  have hfact : ∏ k ∈ range m, ((k : ℝ) + 1) = (m.factorial : ℝ) := by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  have hrq' : ∏ k ∈ range q, ((6 : ℝ) + k) =
      (∏ k ∈ range i, ((6 : ℝ) + k)) * ∏ k ∈ range m, ((6 : ℝ) + i + k) := by
    rw [← hcardsplit, add_comm m i, Finset.prod_range_add]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by push_cast; ring
  have hqf : (q.factorial : ℝ) = (m.factorial : ℝ) * ∏ k ∈ range i, ((q : ℝ) - k) := by
    have h := Nat.factorial_mul_descFactorial hiq
    rw [show q - i = m by omega] at h
    rw [← h, Nat.cast_mul, descFactorial_cast q i hiq]
  rw [hfact, hrq', hqf]
  have hR' : 0 < ∏ k ∈ range m, ((6 : ℝ) + i + k) := Finset.prod_pos fun k _ => by positivity
  have hmf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hPd : 0 < ∏ x ∈ S1, ((6 : ℝ) + q + d x) :=
    Finset.prod_pos fun x hx => by have := hd1 x hx; positivity
  have hdnn : 0 ≤ ∏ x ∈ S1, d x := Finset.prod_nonneg fun x hx => by linarith [hd1 x hx]
  have hRi : 0 < ∏ k ∈ range i, ((6 : ℝ) + k) := Finset.prod_pos fun k _ => by positivity
  have hQi : 0 < ∏ k ∈ range i, ((q : ℝ) - k) := Finset.prod_pos fun k hk => by
    have := Finset.mem_range.1 hk
    have : (k : ℝ) + 1 ≤ q := by exact_mod_cast (show k + 1 ≤ q by omega)
    linarith
  rcases Nat.even_or_odd i with heven | hodd
  · rw [heven.neg_one_pow, one_mul]
    by_cases hi_lt : i < q
    · -- Even `i < q` implies `i ≤ q - 2`, covered by `prod_rhoB_six_8_6` / `prod_rhoB_six_10_8`
      have hrho := prod_rhoB_six_of_even_lt hq heven hi_lt
      have hratio : ∏ x ∈ S1, d x / ((6 : ℝ) + q + d x) ≤
          ∏ k ∈ range i, ((q : ℝ) - 1 + (q - 1 - k : ℕ)) /
            ((6 : ℝ) + q + ((q : ℝ) - 1 + (q - 1 - k : ℕ))) := by
        simpa using prod_ratio_le 6 q q (by omega) (by omega) S1 d y hd1 hdy hyq hyinj
      set T := ∏ k ∈ range i, ((q : ℝ) - 1 + (q - 1 - k : ℕ)) /
        ((6 : ℝ) + q + ((q : ℝ) - 1 + (q - 1 - k : ℕ)))
      have hT : (∏ k ∈ range i, rhoB 6 q q k) * ∏ k ∈ range i, ((q : ℝ) - k) =
          T * ∏ k ∈ range i, ((6 : ℝ) + k) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        have hqk : (q : ℝ) - k ≠ 0 := by
          have : (k : ℝ) + 1 ≤ q := by exact_mod_cast (show k + 1 ≤ q by omega)
          linarith
        have hden : (6 : ℝ) + 2 * q + q - 2 - k ≠ 0 := by
          have : (k : ℝ) + 1 ≤ q := by exact_mod_cast (show k + 1 ≤ q by omega)
          have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
          linarith
        have hden2 : (6 : ℝ) + q + ((q : ℝ) - 1 + ((q : ℝ) - 1 - k)) ≠ 0 := by
          have : (k : ℝ) + 1 ≤ q := by exact_mod_cast (show k + 1 ≤ q by omega)
          have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
          linarith
        unfold rhoB
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        rw [div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff
          (mul_ne_zero hden hqk) hden2]
        ring
      have hdΦ : ∏ x ∈ S1, d x = (∏ x ∈ S1, d x / ((6 : ℝ) + q + d x)) *
          ∏ x ∈ S1, ((6 : ℝ) + q + d x) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun x hx => by have := hd1 x hx; field_simp
      have key : (∏ x ∈ S1, d x) * ∏ k ∈ range i, ((6 : ℝ) + k) ≤
          (∏ x ∈ S1, ((6 : ℝ) + q + d x)) * ∏ k ∈ range i, ((q : ℝ) - k) := by
        rw [hdΦ]
        calc (∏ x ∈ S1, d x / ((6 : ℝ) + q + d x)) * (∏ x ∈ S1, ((6 : ℝ) + q + d x)) *
              ∏ k ∈ range i, ((6 : ℝ) + k)
            ≤ T * (∏ x ∈ S1, ((6 : ℝ) + q + d x)) * ∏ k ∈ range i, ((6 : ℝ) + k) := by gcongr
          _ = (∏ x ∈ S1, ((6 : ℝ) + q + d x)) *
              ((∏ k ∈ range i, rhoB 6 q q k) * ∏ k ∈ range i, ((q : ℝ) - k)) := by rw [hT]; ring
          _ ≤ (∏ x ∈ S1, ((6 : ℝ) + q + d x)) * (1 * ∏ k ∈ range i, ((q : ℝ) - k)) := by gcongr
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_left key (le_of_lt (mul_pos hmf hR'))
      nlinarith [this]
    · -- Full horizontal strip `i = q`, `m = 0`: bound `d(x) ≤ q + y(x) - G.colLen (y x)`
      have hi_eq : i = q := by omega
      have hm0 : m = 0 := by omega
      -- Simplify `m = 0` factors (`m! = 1`, `∏_{k < 0} = 1`, `∏_{k < q} (q - k) = q!`)
      have hQfull : ∏ k ∈ range q, ((q : ℝ) - k) = (q.factorial : ℝ) := by
        have := hqf; rw [hm0, hi_eq] at this; simpa using this.symm
      rw [hm0, hi_eq, hQfull]
      simp only [Nat.factorial_zero, Nat.cast_one, Finset.range_zero, Finset.prod_empty, one_mul,
        mul_one]
      exact full_horizontal_strip_bound hq G hGcol hGrow hnot hhor hμrow hmem hS1 hi_eq
        hd1 hyq hyinj (fun x hx => (Finset.mem_filter.1 hx).1)
  · rw [hodd.neg_one_pow]
    have h1 : 0 ≤ (∏ k ∈ range m, ((6 : ℝ) + i + k)) * (∏ x ∈ S1, ((6 : ℝ) + q + d x)) *
        ((m.factorial : ℝ) * ∏ k ∈ range i, ((q : ℝ) - k)) := by positivity
    have h2 : (m.factorial : ℝ) * (-1 * ∏ x ∈ S1, d x) *
        ((∏ k ∈ range i, ((6 : ℝ) + k)) * ∏ k ∈ range m, ((6 : ℝ) + i + k)) ≤ 0 := by
      have : 0 ≤ (m.factorial : ℝ) * (∏ x ∈ S1, d x) *
          ((∏ k ∈ range i, ((6 : ℝ) + k)) * ∏ k ∈ range m, ((6 : ℝ) + i + k)) := by positivity
      linarith
    linarith

/-- Integer cleared-denominator verification of the repaired eigenvalue for a bad shape `(q, g1)`
and lower-strip counts `(a, b)` in rows `q - 2` and `q - 1`. -/
def badRepairedInt (q g1 a b : ℕ) : ℤ :=
  let s := q + g1
  let i := a + b
  let pRqd := (∏ k ∈ range a, (6 + q + (q + g1 - 3 - k))) *
              (∏ j ∈ range b, (6 + q + (2 * q - 2 - j)))
  let dR := ∏ k ∈ range i, (6 + k)
  let pD := (∏ k ∈ range a, (q + g1 - 3 - k)) * (∏ j ∈ range b, (2 * q - 2 - j))
  let dQ := ∏ k ∈ range i, (q - k)
  let sumQD := (∑ k ∈ range a, (q + (q + g1 - 3 - k))) + (∑ j ∈ range b, (q + (2 * q - 2 - j)))
  let sumI := ∑ k ∈ range i, k
  let l1 : ℤ := (sumQD : ℤ) - (sumI : ℤ)
  let lQ := if i = q then (∏ k ∈ range a, (q + g1 - 2 - k)) * (∏ j ∈ range b, (2 *
    q - 1 - j)) else 0
  let dS := s.descFactorial q
  (pRqd : ℤ) * ((dQ * s * dS : ℕ) : ℤ)
    - (if i % 2 = 0 then (pD : ℤ) else -(pD : ℤ)) * ((dR * s * dS : ℕ) : ℤ)
    - l1 * ((dR * dQ * dS : ℕ) : ℤ)
    + (lQ : ℤ) * ((dR * dQ * s : ℕ) : ℤ)

private def checkBadAll : Bool :=
  ([(8, 0), (8, 1), (8, 2), (10, 0)] : List (ℕ × ℕ)).all fun p =>
    (List.range (p.2 + 1)).all fun a =>
      (List.range (p.1 - p.2 + 1)).all fun b =>
        decide (0 ≤ badRepairedInt p.1 p.2 a b)

private theorem checkBadAll_eq_true : checkBadAll = true := by decide

private theorem badRepairedInt_nonneg {q g1 a b : ℕ}
    (hqg : (q = 8 ∧ g1 ≤ 2) ∨ (q = 10 ∧ g1 = 0)) (ha : a ≤ g1) (hb : b ≤ q - g1) :
    0 ≤ badRepairedInt q g1 a b := by
  have h := checkBadAll_eq_true
  unfold checkBadAll at h
  rw [List.all_eq_true] at h
  have hmem : (q, g1) ∈ ([(8, 0), (8, 1), (8, 2), (10, 0)] : List (ℕ × ℕ)) := by
    rcases hqg with ⟨rfl, hg⟩ | ⟨rfl, rfl⟩
    · interval_cases g1 <;> simp
    · simp
  have hp := h (q, g1) hmem
  rw [List.all_eq_true] at hp
  have ha' := hp a (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at ha'
  have hb' := ha' b (List.mem_range.2 (by omega))
  exact of_decide_eq_true hb'

private theorem exceptional_strip_terms {q s g1 m a b : ℕ}
    (hq3 : 3 ≤ q) (hs_eq : s = q + g1) (ha_le : a ≤ g1)
    (hcardsplit : m + (a + b) = q) (S : Finset (ℕ × ℕ))
    (hS0 : S.filter (fun x => x.1 = 0) = (range m).image (fun k => ((0 : ℕ), s + k))) :
    let S1 := S.filter (fun x => ¬ x.1 = 0)
    let Sa := (range a).image (fun k => (q - 2, q + k))
    let Sb := (range b).image (fun j => (q - 1, g1 + j))
    Disjoint Sa Sb → S1 = Sa ∪ Sb →
    let i := a + b
    let pRqd : ℕ := (∏ k ∈ range a, (6 + q + (q + g1 - 3 - k))) *
                  (∏ j ∈ range b, (6 + q + (2 * q - 2 - j)))
    let dR : ℕ := ∏ k ∈ range i, (6 + k)
    let pD : ℕ := (∏ k ∈ range a, (q + g1 - 3 - k)) * (∏ j ∈ range b, (2 * q - 2 - j))
    let dQ : ℕ := ∏ k ∈ range i, (q - k)
    let sumQD : ℕ := (∑ k ∈ range a, (q + (q + g1 - 3 - k))) + (∑ j ∈ range b, (q + (2 *
      q - 2 - j)))
    let sumI : ℕ := ∑ k ∈ range i, k
    let lQ : ℕ := if i = q then (∏ k ∈ range a, (q + g1 - 2 - k)) * (∏ j ∈ range b, (2 *
      q - 1 - j)) else 0
    let dS : ℕ := s.descFactorial q
    ((∏ x ∈ S, ((6 : ℝ) + s + q - 1 - ((x.2 : ℝ) - x.1))) /
      (∏ k ∈ range q, ((6 : ℝ) + k)) = (pRqd : ℝ) / (dR : ℝ)) ∧
    ((∏ x ∈ S, (1 - (s : ℝ) + ((x.2 : ℝ) - x.1))) / (q.factorial : ℝ) =
      ((if i % 2 = 0 then (pD : ℤ) else -(pD : ℤ) : ℤ) : ℝ) / (dQ : ℝ)) ∧
    (((∑ x ∈ S, ((s : ℝ) + q - 1 - ((x.2 : ℝ) - x.1))) - ∑ k ∈ range q, (k : ℝ)) / (s : ℝ) =
      (((sumQD : ℤ) - (sumI : ℤ) : ℤ) : ℝ) / (s : ℝ)) ∧
    ((∏ x ∈ S, ((s : ℝ) - ((x.2 : ℝ) - x.1))) / (s.descFactorial q : ℝ) =
      (lQ : ℝ) / (dS : ℝ)) := by
  intro S1 Sa Sb hdisj hS1_eq i pRqd dR pD dQ sumQD sumI lQ dS
  -- Helper: evaluate `s - 1 - c + r` on `Sa` and `Sb`
  have hd_a : ∀ k ∈ range a, (s : ℝ) - 1 - ((q + k : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) =
      ((q + g1 - 3 - k : ℕ) : ℝ) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [hs_eq]; push_cast; ring
  have hd_b : ∀ j ∈ range b, (s : ℝ) - 1 - ((g1 + j : ℕ) : ℝ) + ((q - 1 : ℕ) : ℝ) =
      ((2 * q - 2 - j : ℕ) : ℝ) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [hs_eq]; push_cast; ring
  -- Term 1: `A / P_6 = pRqd / dR`
  have hT1 : (∏ x ∈ S, ((6 : ℝ) + s + q - 1 - ((x.2 : ℝ) - x.1))) /
      (∏ k ∈ range q, ((6 : ℝ) + k)) = (pRqd : ℝ) / (dR : ℝ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => x.1 = 0), hS0,
      Finset.prod_image (fun k _ k' _ h => by simpa using h)]
    have hA0 : ∏ k ∈ range m, ((6 : ℝ) + s + q - 1 - ((((0 : ℕ), s + k).2 : ℝ) - (((0 : ℕ), s +
      k).1 : ℝ))) =
        ∏ k ∈ range m, ((6 : ℝ) + i + k) := by
      rw [← Finset.prod_range_reflect (fun k => (6 : ℝ) + i + k) m]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have : (m : ℝ) + i = q := by exact_mod_cast hcardsplit
      push_cast; linarith
    have hA1 : ∏ x ∈ S1, ((6 : ℝ) + s + q - 1 - ((x.2 : ℝ) - x.1)) = (pRqd : ℝ) := by
      rw [hS1_eq, Finset.prod_union hdisj,
        Finset.prod_image (fun k _ k' _ h => by simpa using h),
        Finset.prod_image (fun j _ j' _ h => by simpa using h)]
      simp only [pRqd, Nat.cast_mul, Nat.cast_prod]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have := hd_a k hk; simp only [Nat.cast_add, Nat.cast_ofNat] at this ⊢; linarith
      · refine Finset.prod_congr rfl fun j hj => ?_
        have := hd_b j hj; simp only [Nat.cast_add, Nat.cast_ofNat] at this ⊢; linarith
    have hP6 : ∏ k ∈ range q, ((6 : ℝ) + k) = (dR : ℝ) * ∏ k ∈ range m, ((6 : ℝ) + i + k) := by
      rw [← hcardsplit, add_comm m i, Finset.prod_range_add]
      congr 1
      · simp [dR]
      · exact Finset.prod_congr rfl fun k _ => by push_cast; ring
    have hR' : (∏ k ∈ range m, ((6 : ℝ) + i + k)) ≠ 0 :=
      (Finset.prod_pos fun k _ => by positivity).ne'
    rw [hA0, hA1, hP6, mul_comm (∏ k ∈ range m, _), mul_div_mul_right _ _ hR']
  -- Term 2: `B / q! = (-1)^i * pD / dQ`
  have hT2 : (∏ x ∈ S, (1 - (s : ℝ) + ((x.2 : ℝ) - x.1))) / (q.factorial : ℝ) =
      ((if i % 2 = 0 then (pD : ℤ) else -(pD : ℤ) : ℤ) : ℝ) / (dQ : ℝ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => x.1 = 0), hS0,
      Finset.prod_image (fun k _ k' _ h => by simpa using h)]
    have hB0 : ∏ k ∈ range m, (1 - (s : ℝ) + ((((0 : ℕ), s + k).2 : ℝ) - (((0 : ℕ), s +
      k).1 : ℝ))) =
        (m.factorial : ℝ) := by
      rw [← Finset.prod_range_add_one_eq_factorial]
      push_cast
      exact Finset.prod_congr rfl fun k _ => by ring
    have hB1 : ∏ x ∈ S1, (1 - (s : ℝ) + ((x.2 : ℝ) - x.1)) = (-1 : ℝ) ^ i * (pD : ℝ) := by
      have hneg : (-1 : ℝ) ^ i = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b := pow_add (-1 : ℝ) a b
      rw [hS1_eq, Finset.prod_union hdisj,
        Finset.prod_image (fun k _ k' _ h => by simpa using h),
        Finset.prod_image (fun j _ j' _ h => by simpa using h), hneg]
      simp only [pD, Nat.cast_mul, Nat.cast_prod]
      have hPa : ∏ k ∈ range a, (1 - (s : ℝ) + (((q + k : ℕ) : ℝ) - ((q - 2 : ℕ) : ℝ))) =
          (-1 : ℝ) ^ a * ∏ k ∈ range a, ((q + g1 - 3 - k : ℕ) : ℝ) := by
        rw [show (-1 : ℝ) ^ a = ∏ _k ∈ range a, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have := hd_a k hk; linarith
      have hPb : ∏ j ∈ range b, (1 - (s : ℝ) + (((g1 + j : ℕ) : ℝ) - ((q - 1 : ℕ) : ℝ))) =
          (-1 : ℝ) ^ b * ∏ j ∈ range b, ((2 * q - 2 - j : ℕ) : ℝ) := by
        rw [show (-1 : ℝ) ^ b = ∏ _j ∈ range b, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have := hd_b j hj; linarith
      rw [hPa, hPb]; ring
    have hqf : (q.factorial : ℝ) = (m.factorial : ℝ) * (dQ : ℝ) := by
      have hiq : i ≤ q := by omega
      have h := Nat.factorial_mul_descFactorial hiq
      rw [show q - i = m by omega] at h
      rw [← h, Nat.cast_mul, descFactorial_cast q i hiq]
      congr 1
      simp only [dQ, Nat.cast_prod]
      refine Finset.prod_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      rw [Nat.cast_sub (by omega)]
    have hsign : (-1 : ℝ) ^ i * (pD : ℝ) = ((if i % 2 = 0 then
      (pD : ℤ) else -(pD : ℤ) : ℤ) : ℝ) := by
      rcases Nat.even_or_odd i with hev | hod
      · have hmod : i % 2 = 0 := Nat.even_iff.1 hev
        rw [hev.neg_one_pow, one_mul, ite_eq_left hmod]; push_cast; rfl
      · have hmod : i % 2 ≠ 0 := by rw [Nat.odd_iff.1 hod]; omega
        rw [hod.neg_one_pow, ite_eq_right hmod]; push_cast; ring
    have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    rw [hB0, hB1, hqf, hsign, mul_div_mul_left _ _ hmf]
  -- Term 3: `L1 / s = (sumQD - sumI) / s`
  have hT3 : ((∑ x ∈ S, ((s : ℝ) + q - 1 - ((x.2 : ℝ) - x.1))) - ∑ k ∈ range q, (k : ℝ)) / (s : ℝ) =
      (((sumQD : ℤ) - (sumI : ℤ) : ℤ) : ℝ) / (s : ℝ) := by
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => x.1 = 0), hS0,
      Finset.sum_image (fun k _ k' _ h => by simpa using h)]
    have hL0 : ∑ k ∈ range m, ((s : ℝ) + q - 1 - ((((0 : ℕ), s + k).2 : ℝ) - (((0 : ℕ), s +
      k).1 : ℝ))) =
        ∑ k ∈ range m, ((i : ℝ) + k) := by
      rw [← Finset.sum_range_reflect (fun k => (i : ℝ) + k) m]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have : (m : ℝ) + i = q := by exact_mod_cast hcardsplit
      push_cast; linarith
    have hL1 : ∑ x ∈ S1, ((s : ℝ) + q - 1 - ((x.2 : ℝ) - x.1)) = (sumQD : ℝ) := by
      rw [hS1_eq, Finset.sum_union hdisj,
        Finset.sum_image (fun k _ k' _ h => by simpa using h),
        Finset.sum_image (fun j _ j' _ h => by simpa using h)]
      simp only [sumQD, Nat.cast_add, Nat.cast_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have := hd_a k hk; simp only [Nat.cast_add] at this ⊢; linarith
      · refine Finset.sum_congr rfl fun j hj => ?_
        have := hd_b j hj; simp only [Nat.cast_add] at this ⊢; linarith
    have hsumq : ∑ k ∈ range q, (k : ℝ) = (sumI : ℝ) + ∑ k ∈ range m, ((i : ℝ) + k) := by
      rw [← hcardsplit, add_comm m i, Finset.sum_range_add]
      congr 1
      · simp [sumI]
      · exact Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hL0, hL1, hsumq]
    push_cast; ring
  -- Term 4: `Lq / dS = lQ / dS`
  have hT4 : (∏ x ∈ S, ((s : ℝ) - ((x.2 : ℝ) - x.1))) / (s.descFactorial q : ℝ) =
      (lQ : ℝ) / (dS : ℝ) := by
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => x.1 = 0), hS0,
      Finset.prod_image (fun k _ k' _ h => by simpa using h)]
    by_cases hiq : i = q
    · have hm0 : m = 0 := by omega
      rw [hm0, Finset.range_zero, Finset.prod_empty, one_mul]
      simp only [lQ, hiq, ↓reduceIte, Nat.cast_mul, Nat.cast_prod]
      change (∏ x ∈ S1, ((s : ℝ) - ((x.2 : ℝ) - x.1))) = _
      rw [hS1_eq, Finset.prod_union hdisj,
        Finset.prod_image (fun k _ k' _ h => by simpa using h),
        Finset.prod_image (fun j _ j' _ h => by simpa using h)]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        have := hd_a k hk
        have hsub : ((q + g1 - 2 - k : ℕ) : ℝ) = ((q + g1 - 3 - k : ℕ) : ℝ) + 1 := by
          have : q + g1 - 2 - k = (q + g1 - 3 - k) + 1 := by omega
          rw [this]; push_cast; rfl
        rw [hsub]; linarith
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        have := hd_b j hj
        have hsub : ((2 * q - 1 - j : ℕ) : ℝ) = ((2 * q - 2 - j : ℕ) : ℝ) + 1 := by
          have : 2 * q - 1 - j = (2 * q - 2 - j) + 1 := by omega
          rw [this]; push_cast; rfl
        rw [hsub]; linarith
    · have hmpos : 0 < m := by omega
      rw [Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 hmpos) (by simp), zero_mul]
      simp [lQ, hiq]
  exact ⟨hT1, hT2, hT3, hT4⟩

/-- **Repaired eigenvalue positivity on the four bad shapes**. -/
theorem repaired_eigen_nonneg_of_bad {q s : ℕ} (G : YoungDiagram) (hbad : IsBadShape q G)
    (hcardG : G.card = s) (ν : YoungDiagram) (hh : IsHorizStripOver (compDiag G s q) ν)
    (hcard : (ν.cells \ (compDiag G s q).cells).card = q) (hνcol : ν.colLen 0 ≤ q) :
    0 ≤ (∏ x ∈ ν.cells \ (compDiag G s q).cells, ((6 : ℝ) + s + q - 1 - ((x.2 : ℝ) - x.1))) /
          (∏ k ∈ range q, ((6 : ℝ) + k)) -
        (∏ x ∈ ν.cells \ (compDiag G s q).cells, (1 - (s : ℝ) + ((x.2 : ℝ) - x.1))) /
          (q.factorial : ℝ) -
        ((∑ x ∈ ν.cells \ (compDiag G s q).cells, ((s : ℝ) + q - 1 - ((x.2 : ℝ) - x.1))) -
          (∑ k ∈ range q, (k : ℝ))) / (s : ℝ) +
        (∏ x ∈ ν.cells \ (compDiag G s q).cells, ((s : ℝ) - ((x.2 : ℝ) - x.1))) /
          (s.descFactorial q : ℝ) := by
  set g1 := G.rowLen 1
  have hqg : (q = 8 ∧ g1 ≤ 2) ∨ (q = 10 ∧ g1 = 0) := by
    rcases hbad with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3⟩
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h1, h3⟩
  have hG0 : G.rowLen 0 = q := by
    rcases hbad with ⟨rfl, h, -, -⟩ | ⟨rfl, h, -⟩ <;> exact h
  have hG2 : G.rowLen 2 = 0 := by
    rcases hbad with ⟨-, -, -, h⟩ | ⟨-, -, h⟩
    · exact h
    · have := G.rowLen_anti 1 2 (by omega); omega
  have hGcol2 : G.colLen 0 ≤ 2 := (YoungAux.rowLen_eq_zero_iff G 2).1 hG2
  have hs_eq : s = q + g1 := by
    have hc := YoungAux.card_eq_sum_rowLen G hGcol2
    rw [hcardG, Finset.sum_range_succ, Finset.sum_range_one, hG0] at hc
    exact hc
  have hq3 : 3 ≤ q := by rcases hqg with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  set μ := compDiag G s q with hμdef
  set S := ν.cells \ μ.cells with hSdef
  obtain ⟨hle, hhor⟩ := (isHorizStripOver_iff_rowLen μ ν).1 hh
  have hμrow : ∀ k, k < q → μ.rowLen k = s - G.rowLen (q - 1 - k) := by
    intro k hk; rw [compDiag_rowLen, compRows, ite_eq_left hk]
  have hμ_hi : ∀ k, k < q - 2 → μ.rowLen k = s := by
    intro k hk
    rw [hμrow k (by omega)]
    have : G.rowLen (q - 1 - k) = 0 := (YoungAux.rowLen_eq_zero_iff G _).2 (by omega)
    omega
  have hμ0 : μ.rowLen 0 = s := hμ_hi 0 (by omega)
  have hμ_q2 : μ.rowLen (q - 2) = q := by
    rw [hμrow (q - 2) (by omega), show q - 1 - (q - 2) = 1 by omega]; omega
  have hμ_q1 : μ.rowLen (q - 1) = g1 := by
    rw [hμrow (q - 1) (by omega), show q - 1 - (q - 1) = 0 by omega, hG0]; omega
  have hmem : ∀ x : ℕ × ℕ, x ∈ S ↔ x.2 < ν.rowLen x.1 ∧ μ.rowLen x.1 ≤ x.2 := by
    intro x
    rw [hSdef, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt]
  -- Split `S` into row 0 (`S0`) and lower rows (`S1`), and `S1` into rows `q - 2` and `q - 1`
  set m := ν.rowLen 0 - s
  have hS0 : S.filter (fun x => x.1 = 0) = (range m).image (fun k => ((0 : ℕ), s + k)) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, hmem, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩; rw [hμ0] at h2; exact ⟨c - s, by omega, rfl, by omega⟩
    · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨⟨by omega, by rw [hμ0]; omega⟩, rfl⟩
  set S1 := S.filter (fun x => ¬ x.1 = 0)
  set a := ν.rowLen (q - 2) - q
  set b := ν.rowLen (q - 1) - g1
  have ha_le : a ≤ g1 := by
    have h1 := hhor (q - 3)
    rw [show q - 3 + 1 = q - 2 by omega, hμ_hi (q - 3) (by omega)] at h1
    omega
  have hb_le : b ≤ q - g1 := by
    have h1 := hhor (q - 2)
    rw [show q - 2 + 1 = q - 1 by omega, hμ_q2] at h1
    omega
  have hν_q2_ge : q ≤ ν.rowLen (q - 2) := by
    have := hle (q - 2); rwa [hμ_q2] at this
  have hν_q1_ge : g1 ≤ ν.rowLen (q - 1) := by
    have := hle (q - 1); rwa [hμ_q1] at this
  set Sa := (range a).image (fun k => (q - 2, q + k))
  set Sb := (range b).image (fun j => (q - 1, g1 + j))
  have hdisj : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx1
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 hx2
    have := (Prod.mk.inj h).1; omega
  have hS1_eq : S1 = Sa ∪ Sb := by
    ext ⟨r, c⟩
    simp only [S1, Sa, Sb, Finset.mem_filter, hmem, Finset.mem_union, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hrq : r < q := by
        by_contra hc
        have : ν.rowLen r = 0 := (YoungAux.rowLen_eq_zero_iff ν _).2 (by omega)
        omega
      by_cases hr2 : r = q - 2
      · left; subst hr2; rw [hμ_q2] at h2; exact ⟨c - q, by omega, rfl, by omega⟩
      · by_cases hr1 : r = q - 1
        · right; subst hr1; rw [hμ_q1] at h2; exact ⟨c - g1, by omega, rfl, by omega⟩
        · exfalso
          have hhi : r < q - 2 := by omega
          have h4 := hhor (r - 1)
          rw [show r - 1 + 1 = r by omega, hμ_hi (r - 1) (by omega)] at h4
          rw [hμ_hi r hhi] at h2
          omega
    · rintro (⟨k, hk, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
      · exact ⟨⟨by omega, by rw [hμ_q2]; omega⟩, by omega⟩
      · exact ⟨⟨by omega, by rw [hμ_q1]; omega⟩, by omega⟩
  have hcard0 : (S.filter (fun x => x.1 = 0)).card = m := by
    rw [hS0, Finset.card_image_of_injective _ (fun k k' h => by simpa using h), Finset.card_range]
  have hcard1 : S1.card = a + b := by
    rw [hS1_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun k k' h => by simpa using h),
      Finset.card_image_of_injective _ (fun j j' h => by simpa using h),
      Finset.card_range, Finset.card_range]
  set i := a + b
  have hcardsplit : m + i = q := by
    rw [← hcard0, ← hcard1, Finset.card_filter_add_card_filter_not, hcard]
  set pRqd : ℕ := (∏ k ∈ range a, (6 + q + (q + g1 - 3 - k))) *
                  (∏ j ∈ range b, (6 + q + (2 * q - 2 - j)))
  set dR : ℕ := ∏ k ∈ range i, (6 + k)
  set pD : ℕ := (∏ k ∈ range a, (q + g1 - 3 - k)) * (∏ j ∈ range b, (2 * q - 2 - j))
  set dQ : ℕ := ∏ k ∈ range i, (q - k)
  set sumQD : ℕ := (∑ k ∈ range a, (q + (q + g1 - 3 - k))) + (∑ j ∈ range b, (q + (2 * q - 2 - j)))
  set sumI : ℕ := ∑ k ∈ range i, k
  set lQ : ℕ := if i = q then (∏ k ∈ range a, (q + g1 - 2 - k)) * (∏ j ∈ range b, (2 *
    q - 1 - j)) else 0
  set dS : ℕ := s.descFactorial q
  obtain ⟨hT1, hT2, hT3, hT4⟩ :=
    exceptional_strip_terms hq3 hs_eq ha_le hcardsplit S hS0 hdisj hS1_eq
  -- Combine via `badRepairedInt_nonneg`
  rw [hT1, hT2, hT3, hT4]
  have hdR_pos : (0 : ℝ) < dR := by
    have : 0 < dR := Finset.prod_pos fun k _ => by omega
    exact_mod_cast this
  have hdQ_pos : (0 : ℝ) < dQ := by
    have : 0 < dQ := Finset.prod_pos fun k hk => by have := Finset.mem_range.1 hk; omega
    exact_mod_cast this
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hdS_pos : (0 : ℝ) < dS := by
    have : 0 < dS := by rw [Nat.descFactorial_pos]; omega
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (dR : ℝ) * (dQ : ℝ) * (s : ℝ) * (dS : ℝ) := by positivity
  have hint := badRepairedInt_nonneg hqg ha_le hb_le
  have hreal : (0 : ℝ) ≤ (badRepairedInt q g1 a b : ℝ) := by exact_mod_cast hint
  have hcomb : ((pRqd : ℝ) / (dR : ℝ) -
      ((if i % 2 = 0 then (pD : ℤ) else -(pD : ℤ) : ℤ) : ℝ) / (dQ : ℝ) -
      (((sumQD : ℤ) - (sumI : ℤ) : ℤ) : ℝ) / (s : ℝ) + (lQ : ℝ) / (dS : ℝ)) *
      ((dR : ℝ) * (dQ : ℝ) * (s : ℝ) * (dS : ℝ)) = (badRepairedInt q g1 a b : ℝ) := by
    have hbad_eq : badRepairedInt q g1 a b =
        (pRqd : ℤ) * ((dQ * s * dS : ℕ) : ℤ)
          - (if i % 2 = 0 then (pD : ℤ) else -(pD : ℤ)) * ((dR * s * dS : ℕ) : ℤ)
          - ((sumQD : ℤ) - (sumI : ℤ)) * ((dR * dQ * dS : ℕ) : ℤ)
          + (lQ : ℤ) * ((dR * dQ * s : ℕ) : ℤ) := by
      unfold badRepairedInt
      simp only [pRqd, dR, pD, dQ, sumQD, sumI, lQ, dS, i, hs_eq]
    rw [hbad_eq]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp
  exact nonneg_of_mul_nonneg_left (hcomb.symm ▸ hreal) hden_pos

end ExceptionalStrips

section ExceptionalCore

open scoped ComplexOrder

/-- **Core positivity at `r = 6, q ∈ {8, 10}`**: for a tensor `a` on
`(ℂ^q)^{⊗ s}` whose isotypic components lie in `(q^6)` and a symmetrized product `w`,
`Φ_6(a, w) / 6^{\overline q} - Φ_{-q}(a, w) / (-q)^{\overline q} ≥ 0`. -/
theorem core_nonneg_six_exc {n s : ℕ} (hq : n + 2 = 8 ∨ n + 2 = 10) (a : (Fin s → Fin (n + 2)) →
    ℂ) (ha : ∀ γ : Nat.Partition s, centralProj (d := n + 2) γ *ᵥ a ≠ 0 →
    (YoungDiagram.ofPartition γ).colLen 0 ≤ 6 ∧ (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2) (w
    : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymProdT w) : 0 ≤ mPhi a w (6 : ℂ) / ∏ k ∈ range (n
    + 2), ((6 : ℂ) + k) - mPhi a w (-((n + 2 : ℕ) : ℂ)) / ∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ)
    + k) := by
  have hwS : IsSymT w := isSymT_of_isSymProdT hw
  rw [mPhi_eq_sum_centralProj a w hwS, mPhi_eq_sum_centralProj a w hwS,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun γ _ => ?_
  set a' : (Fin s → Fin (n + 2)) → ℂ := centralProj (d := n + 2) γ *ᵥ a
  by_cases ha'0 : a' = 0
  · have hzero : ∀ z : ℂ, mPhi a' w z = 0 := fun z => by
      simp [mPhi, mVal, ha'0]
    simp [hzero]
  obtain ⟨hγ6, hγq⟩ := ha γ ha'0
  -- Any nonzero isotypic component of `a'` must be `γ`
  have huniq : ∀ γ' : Nat.Partition s, centralProj (d := n + 2) γ' *ᵥ a' ≠ 0 → γ' = γ := by
    intro γ' hne
    by_contra hdiff
    apply hne
    simp only [a', Matrix.mulVec_mulVec, centralProj, ← map_mul,
      centralIdempotent_mul_of_ne hdiff, map_zero, Matrix.zero_mulVec]
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero _)
  have hcpos : (0 : ℂ) ≤ c⁻¹ := by
    have : c⁻¹ = ((((n + 1).factorial : ℝ) ^ s)⁻¹ : ℝ) := by simp [c]
    rw [this]; exact Complex.zero_le_real.2 (by positivity)
  have hH : ∀ z : ℂ, mPhi a' w z = c⁻¹ * ((-1) ^ (n + 2) * ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν
      : Nat.Partition (s * (n + 1) + (n + 2)), skewContentProd (YoungDiagram.ofPartition μ)
      (YoungDiagram.ofPartition ν) (1 - z - s - (n + 2)) * eigenW (dualTN a') w μ ν) := by
    intro z
    rw [eq_inv_mul_iff_mul_eq₀ hc, ← mPhi_eq_sum_eigenW _ w hwS]
    have h := mPhi_hodge a' w hwS z
    rw [Fintype.card_fin] at h
    rw [h]; congr 1
    exact (mPhi_relabel eB (dualT a') w _).symm
  set P6 : ℂ := ∏ k ∈ range (n + 2), ((6 : ℂ) + k)
  set Pq : ℂ := ∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k)
  have hPq : Pq = (-1) ^ (n + 2) * ((n + 2).factorial : ℂ) := prod_neg_add_range (n + 2)
  have hP6R : P6 = ((∏ k ∈ range (n + 2), ((6 : ℝ) + k) : ℝ) : ℂ) := by simp [P6]
  have hP6pos : (0 : ℝ) < ∏ k ∈ range (n + 2), ((6 : ℝ) + k) :=
    Finset.prod_pos fun k _ => by positivity
  have hfpos : (0 : ℝ) < ((n + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hX : mPhi a' w (6 : ℂ) / P6 - mPhi a' w (-((n + 2 : ℕ) : ℂ)) / Pq =
      c⁻¹ * ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        eigenW (dualTN a') w μ ν * ((-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
              (YoungDiagram.ofPartition ν) (1 - 6 - s - (n + 2)) / P6 -
            (-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
              (YoungDiagram.ofPartition ν) (1 - (-((n + 2 : ℕ) : ℂ)) - s - (n + 2)) / Pq) := by
    rw [hH, hH]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  -- Helper: from `eigenW (dualTN a') w μ ν ≠ 0`, deduce `μ = γ^c`, horizontal strip, card, colLen
  have hEinfo : ∀ (μ : Nat.Partition (s * (n + 1))) (ν : Nat.Partition (s * (n + 1) + (n + 2))),
      eigenW (dualTN a') w μ ν ≠ 0 →
        YoungDiagram.ofPartition μ = compDiag (YoungDiagram.ofPartition γ) s (n + 2) ∧
        IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) ∧
        ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card = n + 2 ∧
        (YoungDiagram.ofPartition ν).colLen 0 ≤ n + 2 := by
    intro μ ν hE0
    have hle : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν := by
      by_contra h; exact hE0 (eigenW_eq_zero_of_not_le _ w h)
    have hhor : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) := by
      by_contra h; exact hE0 (eigenW_eq_zero_of_not_horiz _ w hwS h)
    have hcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ n + 2 := by
      by_contra h; exact hE0 (eigenW_eq_zero_of_lt_colLen _ w (by omega))
    have hproj : centralProj (d := n + 2) μ *ᵥ dualTN a' ≠ 0 := fun h =>
      hE0 (eigenW_eq_zero_of_proj _ w ν h)
    obtain ⟨γ', hγ'a, hμγ'⟩ := exists_of_centralProj_dualTN_ne_zero a' μ hproj
    have hγeq : γ' = γ := huniq γ' hγ'a
    subst hγeq
    have hcard : ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card =
        n + 2 := by
      rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hle)]
      have h1 := YoungDiagram.card_ofPartition ν
      have h2 := YoungDiagram.card_ofPartition μ
      simp only [YoungDiagram.card] at h1 h2; omega
    exact ⟨hμγ', hhor, hcard, hcol⟩
  by_cases hbad : IsBadShape (n + 2) (YoungDiagram.ofPartition γ)
  · -- Bad shape: subtract the nonnegative product-contraction correction `mSum 1 a' w / s - mSum
    -- (n + 2) a' w / s^{\underline (n + 2)}`
    have hqs : n + 2 ≤ s := by
      have hG0 : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2 := by
        rcases hbad with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _⟩ <;> omega
      have hb := rowLen_zero_le_card (YoungDiagram.ofPartition γ)
      rw [hG0, YoungDiagram.card_ofPartition] at hb
      exact hb
    have hcorr : 0 ≤ mSum 1 a' w / (s : ℂ) - mSum (n + 2) a' w / (s.descFactorial (n + 2) : ℂ) :=
      sub_nonneg.2 (mSum_q_div_le_mSum_one_div (by omega) hqs a' w hw)
    suffices hrep : 0 ≤ (mPhi a' w (6 : ℂ) / P6 - mPhi a' w (-((n + 2 : ℕ) : ℂ)) / Pq) -
        (mSum 1 a' w / (s : ℂ) - mSum (n + 2) a' w / (s.descFactorial (n + 2) : ℂ)) by
      have := add_nonneg hrep hcorr
      simpa using this
    rw [hX, mSum_one_eq_eigenW a' w hwS, mSum_q_eq_eigenW a' w hwS]
    have hcomb : c⁻¹ * (∑ μ, ∑ ν, eigenW (dualTN a') w μ ν * ((-1) ^ (n + 2) * skewContentProd
        (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) (1 - 6 - s - (n + 2)) / P6 -
        (-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)
        (1 - (-((n + 2 : ℕ) : ℂ)) - s - (n + 2)) / Pq)) - ((c⁻¹ * ∑ μ, ∑ ν, eigenW (dualTN a') w μ
        ν * (if ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card = n
        + 2
           then (∑ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
             ((s : ℂ) + (n + 2 : ℕ) - 1 - ((x.2 : ℂ) - x.1))) - ∑ i ∈ range (n + 2), (i : ℂ)
           else 0)) / (s : ℂ) -
         (c⁻¹ * ∑ μ, ∑ ν, eigenW (dualTN a') w μ ν *
          (if ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card = n + 2
           then ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
             ((s : ℂ) - ((x.2 : ℂ) - x.1))
           else 0)) / (s.descFactorial (n + 2) : ℂ)) =
        c⁻¹ * ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          eigenW (dualTN a') w μ ν * (((-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition
          μ) (YoungDiagram.ofPartition ν) (1 - 6 - s - (n + 2)) / P6 - (-1) ^ (n + 2) *
          skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) (1 - (-((n + 2
          : ℕ) : ℂ)) - s - (n + 2)) / Pq) - (if ((YoungDiagram.ofPartition ν).cells \
          (YoungDiagram.ofPartition μ).cells).card = n + 2
              then (∑ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
                ((s : ℂ) + (n + 2 : ℕ) - 1 - ((x.2 : ℂ) - x.1))) - ∑ i ∈ range (n + 2), (i : ℂ)
              else 0) / (s : ℂ) +
             (if ((YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells).card =
               n + 2
              then ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
                ((s : ℂ) - ((x.2 : ℂ) - x.1))
              else 0) / (s.descFactorial (n + 2) : ℂ)) := by
      simp only [mul_div_assoc, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hcomb]
    refine mul_nonneg hcpos (Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_)
    by_cases hE0 : eigenW (dualTN a') w μ ν = 0
    · rw [hE0, zero_mul]
    obtain ⟨hμγ, hhor, hcard, hcol⟩ := hEinfo μ ν hE0
    have hrepR := repaired_eigen_nonneg_of_bad (YoungDiagram.ofPartition γ) hbad
      (YoungDiagram.card_ofPartition γ) (YoungDiagram.ofPartition ν)
      (hμγ ▸ hhor) (hμγ ▸ hcard) hcol
    rw [← hμγ] at hrepR
    set S := (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells
    have h1 : (-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
        (YoungDiagram.ofPartition ν) (1 - 6 - s - (n + 2)) =
        ((∏ x ∈ S, ((6 : ℝ) + s + (n + 2 : ℕ) - 1 - ((x.2 : ℝ) - x.1)) : ℝ) : ℂ) := by
      have h := skewContentProd_dual (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)
        (n + 2) hcard 6 s
      simpa [S] using h
    have h2 : skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)
        (1 - (-((n + 2 : ℕ) : ℂ)) - s - (n + 2)) =
        ((∏ x ∈ S, (1 - (s : ℝ) + ((x.2 : ℝ) - x.1)) : ℝ) : ℂ) := by
      rw [← skewContentProd_dual' _ _ s]; congr 1; push_cast; ring
    have hbr : ((-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
        (YoungDiagram.ofPartition ν) (1 - 6 - s - (n + 2)) / P6 - (-1) ^ (n + 2) * skewContentProd
        (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) (1 - (-((n + 2 : ℕ) : ℂ)) - s -
        (n + 2)) / Pq) - (if S.card = n + 2
         then (∑ x ∈ S, ((s : ℂ) + (n + 2 : ℕ) - 1 - ((x.2 : ℂ) - x.1))) - ∑ i ∈ range (n + 2),
           (i : ℂ)
         else 0) / (s : ℂ) +
        (if S.card = n + 2
         then ∏ x ∈ S, ((s : ℂ) - ((x.2 : ℂ) - x.1))
         else 0) / (s.descFactorial (n + 2) : ℂ) =
        (((∏ x ∈ S, ((6 : ℝ) + s + (n + 2 : ℕ) - 1 - ((x.2 : ℝ) - x.1))) / (∏ k ∈ range (n + 2),
          ((6 : ℝ) + k)) - (∏ x ∈ S, (1 - (s : ℝ) + ((x.2 : ℝ) - x.1))) / ((n + 2).factorial : ℝ)
          - ((∑ x ∈ S, ((s : ℝ) + (n + 2 : ℕ) - 1 - ((x.2 : ℝ) - x.1))) - (∑ k ∈ range (n + 2), (k
          : ℝ))) / (s : ℝ) + (∏ x ∈ S, ((s : ℝ) - ((x.2 : ℝ) - x.1))) / (s.descFactorial (n + 2) :
          ℝ) : ℝ) : ℂ) := by
      rw [h1, h2, hPq, hP6R, ite_eq_left hcard, ite_eq_left hcard]
      have hs1 : ((-1 : ℂ)) ^ (n + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hf : ((n + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      push_cast
      rw [mul_div_mul_left _ _ hs1]
    rw [hbr]
    exact mul_nonneg (eigenW_nonneg _ w μ ν) (Complex.zero_le_real.2 hrepR)
  · -- Non-bad shape: every term is already nonnegative by `strip_ineq_of_not_bad`
    rw [hX]
    refine mul_nonneg hcpos (Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_)
    by_cases hE0 : eigenW (dualTN a') w μ ν = 0
    · rw [hE0, zero_mul]
    obtain ⟨hμγ, hhor, hcard, hcol⟩ := hEinfo μ ν hE0
    have hstrip := strip_ineq_of_not_bad hq (YoungDiagram.ofPartition γ) hγ6 hγq hbad
      (YoungDiagram.ofPartition ν) (hμγ ▸ hhor) (hμγ ▸ hcard) hcol
    rw [← hμγ] at hstrip
    set A := ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
      ((6 : ℝ) + s + (n + 2 : ℕ) - 1 - ((x.2 : ℝ) - x.1))
    set B := ∏ x ∈ (YoungDiagram.ofPartition ν).cells \ (YoungDiagram.ofPartition μ).cells,
      (1 - (s : ℝ) + ((x.2 : ℝ) - x.1))
    have h1 : (-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
        (YoungDiagram.ofPartition ν) (1 - 6 - s - (n + 2)) = ((A : ℝ) : ℂ) := by
      have h := skewContentProd_dual (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)
        (n + 2) hcard 6 s
      simpa [A] using h
    have h2 : skewContentProd (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν)
        (1 - (-((n + 2 : ℕ) : ℂ)) - s - (n + 2)) = ((B : ℝ) : ℂ) := by
      rw [← skewContentProd_dual' _ _ s]; congr 1; push_cast; ring
    have hbr : (-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
          (YoungDiagram.ofPartition ν) (1 - 6 - s - (n + 2)) / P6 -
        (-1) ^ (n + 2) * skewContentProd (YoungDiagram.ofPartition μ)
          (YoungDiagram.ofPartition ν) (1 - (-((n + 2 : ℕ) : ℂ)) - s - (n + 2)) / Pq =
        ((A / ∏ k ∈ range (n + 2), ((6 : ℝ) + k) - B / ((n + 2).factorial : ℝ) : ℝ) : ℂ) := by
      rw [h1, h2, hPq, hP6R]
      have hs : ((-1 : ℂ)) ^ (n + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hf : ((n + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      push_cast; field_simp
    rw [hbr]
    refine mul_nonneg (eigenW_nonneg _ w μ ν) (Complex.zero_le_real.2 ?_)
    rw [sub_nonneg, div_le_div_iff₀ hfpos hP6pos]
    linarith

/-- Lifting `core_nonneg_six_exc` from `ℂ^q` to `ℂ^d` (analogous to `SWD.r1_nonneg`). -/
theorem r1_nonneg_six_exc {t n d : ℕ} (hq : n + 2 = 8 ∨ n + 2 = 10) (hqd : n + 2 ≤ d)
    (β : Nat.Partition t) (hβ6 : (YoungDiagram.ofPartition β).colLen 0 ≤ 6)
    (hβq : (YoungDiagram.ofPartition β).rowLen 0 ≤ n + 2) (u : (Fin t → Fin d) → ℂ)
    (hu : centralProj β *ᵥ u = u) (w : (Fin (n + 2) → Fin d) → ℂ)
    (hw : IsSymProdT w) (hwl : IsLowT w) :
    0 ≤ mPhi u w (6 : ℂ) / ∏ k ∈ range (n + 2), ((6 : ℂ) + k) -
      mPhi u w (-((n + 2 : ℕ) : ℂ)) / ∏ k ∈ range (n + 2), (-((n + 2 : ℕ) : ℂ) + k) := by
  rw [mPhi_eq_sum_patR u w hwl, mPhi_eq_sum_patR u w hwl, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun H _ => ?_
  obtain ⟨e, he1, he2⟩ := exists_equiv_split H
  have hm : t - H.card ≤ t := Nat.sub_le _ _
  set x : (Fin (t - H.card) ⊕ Fin (t - (t - H.card)) → Fin d) → ℂ :=
    fun F => patR (n + 2) u H (F ∘ e.symm)
  have hrel : ∀ z, mPhi (patR (n + 2) u H) w z = mPhi x w z := fun z =>
    (mPhi_relabel e.symm (patR (n + 2) u H) w z).symm
  have hlo : ∀ F, x F ≠ 0 → ∀ i, (F (Sum.inl i) : ℕ) < n + 2 := by
    intro F hF i
    simp only [x, patR] at hF
    split_ifs at hF with h
    · by_contra hc
      have hm' : e (Sum.inl i) ∈ hiSet (n + 2) (F ∘ e.symm) := by
        simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Equiv.symm_apply_apply]
        omega
      rw [h] at hm'
      exact he1 i hm'
    · exact absurd rfl hF
  have hhi : ∀ F, x F ≠ 0 → ∀ j, n + 2 ≤ (F (Sum.inr j) : ℕ) := by
    intro F hF j
    simp only [x, patR] at hF
    split_ifs at hF with h
    · have hj : e (Sum.inr j) ∈ hiSet (n + 2) (F ∘ e.symm) := by rw [h]; exact he2 j
      simpa [hiSet] using hj
    · exact absurd rfl hF
  rw [hrel, hrel, mPhi_slice hqd x w hwl hlo hhi, mPhi_slice hqd x w hwl hlo hhi,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun η _ => ?_
  refine core_nonneg_six_exc hq _ ?_ _ (isSymProdT_wLow hqd hw)
  intro γ hγ
  have ha : sliceT hqd x η = slT hqd e (patR (n + 2) u H) η := rfl
  rw [ha, slT_patR hqd e he1 he2] at hγ
  by_cases hη : ∀ j, n + 2 ≤ (η j : ℕ)
  · rw [ite_eq_left hη] at hγ
    have hle : YoungDiagram.ofPartition γ ≤ YoungDiagram.ofPartition β := by
      by_contra hγβ
      apply hγ
      have h0 := tensorAction_conjBlk_mulVec_eq_zero hm e γ β u hu hγβ
      rw [centralProj, ← slT_tensorAction_conjBlk hqd hm e u η, h0]
      funext f; rfl
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ hβ6
      rw [← YoungAux.rowLen_eq_zero_iff]
      have h1 := (le_iff_rowLen_le _ _).1 hle ((YoungDiagram.ofPartition β).colLen 0)
      rw [(YoungAux.rowLen_eq_zero_iff _ _).2 le_rfl] at h1
      omega
    · exact ((le_iff_rowLen_le _ _).1 hle 0).trans hβq
  · rw [ite_eq_right hη, Matrix.mulVec_zero] at hγ
    exact absurd rfl hγ

/-- Product-tensor positivity of `e (F_6 - F_{-q}) e` at `q ∈ {8, 10}`. -/
theorem dot_matchDiff_nonneg_six_exc {t q : ℕ} (hq : q = 8 ∨ q = 10) (β : Nat.Partition t)
    (hβ6 : (YoungDiagram.ofPartition β).colLen 0 ≤ 6)
    (hβq : (YoungDiagram.ofPartition β).rowLen 0 ≤ q)
    (A : Matrix (Fin (t + q)) (Fin (t + q)) ℂ) (hA : A.PosSemidef) (g : Perm (Fin (t + q))) :
    0 ≤ ∑ τ : Perm (Fin (t + q)),
      ((blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q) *
        matchDiff t q 6 *
        (blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q)).coeff τ *
        ∏ i, A i ((g * τ * g⁻¹) i) := by
  obtain ⟨p0, rfl⟩ : ∃ p0, q = p0 + 2 := ⟨q - 2, by omega⟩
  obtain ⟨v, hv, hlow⟩ := exists_gram_low hA (Nat.le_add_left (p0 + 2) t)
    (fun j => g (Fin.natAdd t j))
  rw [← star_tensorVec_comp_dotProduct_tensorAction v hv]
  set U : (Fin t → Fin (t + (p0 + 2))) → ℂ := fun a => ∏ l, v (g (Fin.castAdd (p0 + 2) l)) (a l)
  set W : (Fin (p0 + 2) → Fin (t + (p0 + 2))) → ℂ := fun c => ∏ j, v (g (Fin.natAdd t j)) (c j)
  have hX : (tensorVec fun i => v (g i)) = fun f : Fin (t + (p0 + 2)) → Fin (t + (p0 + 2)) =>
      U (f ∘ Fin.castAdd (p0 + 2)) * W (f ∘ Fin.natAdd t) := by
    funext f
    simp [tensorVec, U, W, Fin.prod_univ_add]
  rw [hX, map_mul, map_mul, star_dotProduct_mul_mul_mulVec _ _
    (tensorAction_pieriIdem_conjTranspose β), tensorAction_pieriIdem_mulVec]
  set u : (Fin t → Fin (t + (p0 + 2))) → ℂ := fun a => ∑ σ : Perm (Fin t),
    spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ * U (a ∘ σ)
  set w : (Fin (p0 + 2) → Fin (t + (p0 + 2))) → ℂ := fun c =>
    ((p0 + 2).factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin (p0 + 2)), W (c ∘ τ)
  have hprod : (fun f : Fin (t + (p0 + 2)) → Fin (t + (p0 + 2)) =>
      (∑ σ : Perm (Fin t), spechtChar β 1 / (t.factorial : ℂ) * spechtChar β σ *
        U (f ∘ Fin.castAdd (p0 + 2) ∘ σ)) *
      (((p0 + 2).factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin (p0 + 2)), W (f ∘ Fin.natAdd t ∘ τ))) =
      prodT u w := rfl
  rw [hprod]
  have hu : centralProj β *ᵥ u = u := by
    have hu' : u = centralProj β *ᵥ U := by
      funext a
      rw [centralProj_eq_sum, Matrix.sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      simp [Matrix.mulVec, dotProduct, permTensorMat_apply]
    rw [hu', Matrix.mulVec_mulVec, centralProj, ← map_mul, centralIdempotent_mul_self]
  have hwP : IsSymProdT w := ⟨fun j => v (g (Fin.natAdd t j)), fun _ => rfl⟩
  have hw : IsSymT w := isSymT_of_isSymProdT hwP
  have hwl : IsLowT w := by
    intro c hc j
    simp only [w] at hc
    obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hc)
    have h1 : v (g (Fin.natAdd t (τ⁻¹ j))) ((c ∘ τ) (τ⁻¹ j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 hτ _ (Finset.mem_univ _)
    have e : τ (τ⁻¹ j) = j := by simp
    simp only [Function.comp_apply, e] at h1
    by_contra hcj
    exact h1 (hlow _ _ (not_lt.1 hcj))
  rw [matchDiff, map_sub, Matrix.sub_mulVec, dotProduct_sub,
    dot_matchF_eq u w hw _ (fun i hi => by positivity),
    dot_matchF_eq u w hw _ (fun i hi => by
      have : (i : ℂ) ≠ ((p0 + 2 : ℕ) : ℂ) := by exact_mod_cast (show i ≠ p0 + 2 by omega)
      intro h; apply this; linear_combination h)]
  exact r1_nonneg_six_exc hq (Nat.le_add_left _ t) β hβ6 hβq u hu w hwP hwl

/-- Combined Pieri inequality at `r = 6, q ∈ {8, 10}`. -/
theorem pieriComb_immanant_nonneg_six_exc {t q : ℕ} (hq : q = 8 ∨ q = 10) (β : Nat.Partition t)
    (hβ6 : (YoungDiagram.ofPartition β).colLen 0 ≤ 6)
    (hβq : (YoungDiagram.ofPartition β).rowLen 0 ≤ q)
    (A : Matrix (Fin (t + q)) (Fin (t + q)) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition (t + q), (∑ k ∈ range (min t q + 1),
      alphaW t q 6 k * pieriCoeff β q k ν) * (normImmanant ν A).re := by
  set e := blockLeftAlg (Nat.le_add_right t q) (centralIdempotent β) * symIdemRight t q
  set y := e * matchDiff t q 6 * e
  have hpos : 0 ≤ ∑ g : Perm (Fin (t + q)), ∑ τ : Perm (Fin (t + q)),
      y.coeff τ * ∏ i, A i ((g * τ * g⁻¹) i) :=
    Finset.sum_nonneg fun g _ => dot_matchDiff_nonneg_six_exc hq β hβ6 hβq A hA g
  rw [sum_conj_eq_sum_spechtChar] at hpos
  have hTr : ∀ ν : Nat.Partition (t + q), LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
      ∑ k ∈ range (min t q + 1), ((alphaW t q 6 k : ℝ) : ℂ) *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchingAvg t q k)) := by
    intro ν
    have h1 : LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchDiff t q 6)) := by
      simp only [y]
      rw [spechtAct_mul, LinearMap.trace_comp_comm', ← spechtAct_mul, ← mul_assoc,
        pieriIdem_mul_self]
    rw [h1, matchDiff_eq, Finset.mul_sum]
    simp_rw [mul_smul_comm]
    exact trace_spechtAct_sum_smul ν _ _ _
  have hNβ : spechtChar β 1 = ((Module.finrank ℂ (spechtSpace β) : ℕ) : ℂ) :=
    spechtChar_one_eq_natCast β
  have hNpos : (0 : ℝ) < (Module.finrank ℂ (spechtSpace β) : ℕ) := by
    exact_mod_cast finrank_spechtSpace_pos β
  have hre : ∀ ν : Nat.Partition (t + q),
      (spechtChar ν 1 * LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) * normImmanant ν A).re =
      (Module.finrank ℂ (spechtSpace β) : ℕ) * ((∑ k ∈ range (min t q + 1),
        alphaW t q 6 k * pieriCoeff β q k ν) * (normImmanant ν A).re) := by
    intro ν
    have hIm := normImmanant_im_eq_zero_of_posSemidef ν hA
    have hI : normImmanant ν A = (((normImmanant ν A).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hIm])
    rw [hTr, hI, Finset.mul_sum, Finset.sum_mul, Complex.re_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpc : pieriCoeff β q k ν = (spechtChar ν 1 *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (e * matchingAvg t q k))).re /
          (Module.finrank ℂ (spechtSpace β) : ℕ) := by
      simp only [pieriCoeff, hNβ, e]
      rw [Complex.div_natCast_re]
    rw [hpc]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      spechtChar_im_eq_zero, mul_zero, zero_mul, sub_zero, add_zero]
    field_simp
  have h0 := (Complex.nonneg_iff.1 hpos).1
  rw [Complex.re_sum] at h0
  simp_rw [hre] at h0
  rw [← Finset.mul_sum] at h0
  exact (mul_nonneg_iff_of_pos_left hNpos).1 h0

private theorem pieriComb_immanant_nonneg_six_exc' {t q n : ℕ} (h : t + q = n)
    (hq : q = 8 ∨ q = 10) (β : Nat.Partition t)
    (hβ6 : (YoungDiagram.ofPartition β).colLen 0 ≤ 6)
    (hβq : (YoungDiagram.ofPartition β).rowLen 0 ≤ q)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    0 ≤ ∑ ν : Nat.Partition n, (∑ k ∈ range (min t q + 1),
      alphaW t q 6 k * pieriCol h β k ν) * (normImmanant ν A).re := by
  subst h
  exact pieriComb_immanant_nonneg_six_exc hq β hβ6 hβq A hA

/-- **First-row height drop for the two exceptional seven-row widths `q ∈ {8, 10}`**. -/
theorem firstRow_height_drop_six_exc (n : ℕ) (lam : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition lam).colLen 0 = 7)
    (hq : (YoungDiagram.ofPartition lam).rowLen 0 = 8 ∨
      (YoungDiagram.ofPartition lam).rowLen 0 = 10) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 ≤ 6) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant lam A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  classical
  set Λ := YoungDiagram.ofPartition lam
  set q := Λ.rowLen 0
  have hΛn : Λ.card = n := YoungDiagram.card_ofPartition lam
  set Bd := tailDiag Λ 6 hh
  have hBq : Bd.card + q = Λ.card := tailDiag_card Λ 6 hh
  have hBcard : Bd.card = n - q := by omega
  set β : Nat.Partition (n - q) := Bd.toPartition hBcard
  have hβ : YoungDiagram.ofPartition β = Bd := YoungDiagram.ofPartition_toPartition hBcard
  have hsum : n - q + q = n := by omega
  have hβ6 : (YoungDiagram.ofPartition β).colLen 0 ≤ 6 := by rw [hβ]; exact tailDiag_colLen Λ 6 hh
  have hβq : (YoungDiagram.ofPartition β).rowLen 0 ≤ q := by
    rw [hβ, tailDiag_rowLen]; exact Λ.rowLen_anti 0 1 (Nat.zero_le _)
  have hf : ∀ ν : Nat.Partition n, 0 < (spechtChar ν 1).re := fun ν => spechtChar_one_re_pos ν
  set pr : Nat.Partition n → ℝ := fun ν => pieriEvalR Bd (YoungDiagram.ofPartition ν) q (6 : ℝ)
  set pq : Nat.Partition n → ℝ := fun ν => pieriEvalR Bd (YoungDiagram.ofPartition ν) q (-(q : ℝ))
  have hzr : ∀ i < q, (((6 : ℝ) : ℝ) : ℂ) + i ≠ 0 := fun i _ => by
    have : (0 : ℝ) < (6 : ℝ) + i := by positivity
    exact_mod_cast this.ne'
  have hzq : ∀ i < q, (((-(q : ℝ)) : ℝ) : ℂ) + i ≠ 0 := fun i hi => by
    have : (-(q : ℝ)) + i ≠ 0 := by
      have : (i : ℝ) + 1 ≤ q := by exact_mod_cast hi
      linarith
    exact_mod_cast this
  have hcomb : ∀ ν, ∑ k ∈ range (min (n - q) q + 1), alphaW (n - q) q 6 k * pieriCol hsum β k ν =
      (spechtChar ν 1).re * (pr ν - pq ν) := by
    intro ν
    have h1 := sum_pieriCol_eq hsum β ν (6 : ℝ) hzr
    have h2 := sum_pieriCol_eq hsum β ν (-(q : ℝ)) hzq
    rw [hβ] at h1 h2
    rw [mul_sub, ← h1, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [alphaW, Nat.cast_ofNat]; ring
  have hnorm : ∀ z : ℝ, (∀ i < q, ((z : ℝ) : ℂ) + i ≠ 0) →
      ∑ ν : Nat.Partition n, (spechtChar ν 1).re * pieriEvalR Bd (YoungDiagram.ofPartition ν) q z =
        ∑ ν : Nat.Partition n, pieriCol hsum β 0 ν := by
    intro z hz
    have h1 : ∀ ν : Nat.Partition n, (spechtChar ν 1).re *
      pieriEvalR Bd (YoungDiagram.ofPartition ν) q z =
        ∑ k ∈ range (min (n - q) q + 1), ((n - q).choose k * q.descFactorial k : ℝ) /
          (∏ i ∈ range k, (z + i)) * pieriCol hsum β k ν := by
      intro ν; rw [sum_pieriCol_eq hsum β ν z hz, hβ]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      rw [← Finset.mul_sum, sum_pieriCol_eq_zero hsum β (Nat.pos_of_ne_zero hk), mul_zero]
    · simp
  have hpq0 : ∀ ν, ν ≠ lam → pq ν = 0 := fun ν hν =>
    pieriEvalR_neg_eq_zero Λ 6 hh (by rw [YoungDiagram.card_ofPartition, hΛn])
      (fun h => hν (ofPartition_injective (n := n) h))
  have hpqlam : 0 < pq lam := pieriEvalR_neg_self_pos Λ 6 hh
  set N0 := ∑ ν, (spechtChar ν 1).re * pr ν
  have hN0 : N0 = (spechtChar lam 1).re * pq lam := by
    have := hnorm (6 : ℝ) hzr
    have h2 := hnorm (-(q : ℝ)) hzq
    rw [show N0 = ∑ ν, (spechtChar ν 1).re * pieriEvalR Bd (YoungDiagram.ofPartition ν) q (6 : ℝ)
      from rfl, this, ← h2, Finset.sum_eq_single lam (fun ν _ hν => by
        change (spechtChar ν 1).re * pq ν = 0
        rw [hpq0 ν hν, mul_zero]) (by simp)]
  have hN0pos : 0 < N0 := by rw [hN0]; exact mul_pos (hf lam) hpqlam
  have hpr_nonneg : ∀ ν, 0 ≤ pr ν := by
    intro ν
    by_cases hc : (YoungDiagram.ofPartition ν).colLen 0 ≤ 6
    · exact pieriEvalR_nonneg _ _ _ _ hc
    · exact (pieriEvalR_eq_zero_of_colLen (tailDiag_colLen Λ 6 hh) (by omega)).ge
  refine ⟨fun ν => (spechtChar ν 1).re * pr ν / N0, fun ν => div_nonneg
    (mul_nonneg (hf ν).le (hpr_nonneg ν)) hN0pos.le, ?_, fun ν hν => ?_, fun A hA => ?_⟩
  · rw [← Finset.sum_div, div_self hN0pos.ne']
  · by_contra hc
    apply hν
    simp only [pr]
    have h0 := pieriEvalR_eq_zero_of_colLen (r := 6) (N := YoungDiagram.ofPartition ν)
      (p := q) (tailDiag_colLen Λ 6 hh) (by omega)
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, h0, mul_zero, zero_div]
  · have h := pieriComb_immanant_nonneg_six_exc' hsum hq β hβ6 hβq A hA
    simp_rw [hcomb] at h
    have hsplit : ∑ ν, (spechtChar ν 1).re * (pr ν - pq ν) * (normImmanant ν A).re =
        ∑ ν, (spechtChar ν 1).re * pr ν * (normImmanant ν A).re -
          (spechtChar lam 1).re * pq lam * (normImmanant lam A).re := by
      rw [← Finset.sum_eq_single (s := Finset.univ) lam (f := fun ν => (spechtChar ν 1).re * pq ν *
        (normImmanant ν A).re) (fun ν _ hν => by rw [hpq0 ν hν, mul_zero, zero_mul]) (by simp),
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hsplit, ← hN0] at h
    have : ∑ ν, (spechtChar ν 1).re * pr ν / N0 * (normImmanant ν A).re =
        (∑ ν, (spechtChar ν 1).re * pr ν * (normImmanant ν A).re) / N0 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [this, le_div_iff₀ hN0pos]
    linarith

end ExceptionalCore

end HD7

section PublicExports

open scoped ComplexOrder

/-- **First-row height drop for cores of height `2 ≤ h ≤ 6`**. -/
theorem height_drop_of_core_le_six {n : ℕ} (p : Nat.Partition n)
    (h2 : 2 ≤ (YoungDiagram.ofPartition p).colLen 0)
    (h6 : (YoungDiagram.ofPartition p).colLen 0 ≤ 6)
    (hsq : (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen 0) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 <
        (YoungDiagram.ofPartition p).colLen 0) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  set r := (YoungDiagram.ofPartition p).colLen 0 - 1
  have hhr : (YoungDiagram.ofPartition p).colLen 0 = r + 1 := by omega
  have hb : (YoungDiagram.ofPartition p).rowLen 1 ≤ (YoungDiagram.ofPartition p).rowLen 0 :=
    (YoungDiagram.ofPartition p).rowLen_anti 0 1 (Nat.zero_le _)
  have htest := HD7.binomial_test_of_le_five (r := r) (by omega) (by omega) (by omega) hb
  obtain ⟨w, hw0, hw1, hsupp, hineq⟩ :=
    firstRow_height_drop_of_binomial_test n r p hhr (by omega) (by omega) htest
  exact ⟨w, hw0, hw1, fun ν hν => by have := hsupp ν hν; omega, hineq⟩

/-- **First-row height drop for all cores of height `2 ≤ h ≤ 7`** (Section 5.1 of
`paper/paper.tex`). -/
theorem height_drop_of_core_le_seven {n : ℕ} (p : Nat.Partition n)
    (h2 : 2 ≤ (YoungDiagram.ofPartition p).colLen 0)
    (h7 : (YoungDiagram.ofPartition p).colLen 0 ≤ 7)
    (hsq : (YoungDiagram.ofPartition p).colLen 0 ≤ (YoungDiagram.ofPartition p).rowLen 0) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 <
        (YoungDiagram.ofPartition p).colLen 0) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  by_cases h6 : (YoungDiagram.ofPartition p).colLen 0 ≤ 6
  · exact height_drop_of_core_le_six p h2 h6 hsq
  have hh7 : (YoungDiagram.ofPartition p).colLen 0 = 7 := by omega
  have hq7 : 7 ≤ (YoungDiagram.ofPartition p).rowLen 0 := by omega
  have hb : (YoungDiagram.ofPartition p).rowLen 1 ≤ (YoungDiagram.ofPartition p).rowLen 0 :=
    (YoungDiagram.ofPartition p).rowLen_anti 0 1 (Nat.zero_le _)
  by_cases hexc : ((YoungDiagram.ofPartition p).rowLen 0 = 8 ∧
      (YoungDiagram.ofPartition p).rowLen 1 = 8) ∨
      ((YoungDiagram.ofPartition p).rowLen 0 = 10 ∧
      (YoungDiagram.ofPartition p).rowLen 1 = 10)
  · have hq810 : (YoungDiagram.ofPartition p).rowLen 0 = 8 ∨
        (YoungDiagram.ofPartition p).rowLen 0 = 10 := by
      rcases hexc with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨w, hw0, hw1, hsupp, hineq⟩ := HD7.firstRow_height_drop_six_exc n p hh7 hq810
    exact ⟨w, hw0, hw1, fun ν hν => by have := hsupp ν hν; omega, hineq⟩
  · have htest := HD7.binomial_test_of_six_not_exc hq7 hb hexc
    obtain ⟨w, hw0, hw1, hsupp, hineq⟩ :=
      firstRow_height_drop_of_binomial_test n 6 p hh7 (by omega) hq7 htest
    exact ⟨w, hw0, hw1, fun ν hν => by have := hsupp ν hν; omega, hineq⟩

end PublicExports

end Lieb.Durfee
