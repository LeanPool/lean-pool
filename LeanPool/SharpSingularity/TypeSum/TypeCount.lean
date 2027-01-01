/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Section2.KernelBound
public import LeanPool.SharpSingularity.Section2.Stirling

/-!
# Counting words by type

* `sum_words_eq_sum_types`: weighting each word by `∏ n_a! / N!` (the reciprocal of the number
  of words of its type) turns a sum over words into a sum over count vectors.
* `card_types_supp_le_real`: at most `(|Λ| N)^k / (k!)²` count vectors have support size `k`.
* `sum_words_supp_le`: the combination, for a weight depending only on the support size.
* `factorial_ge_pow_div_exp`, `types_bound_le_exp`: `k! ≥ (k/e)^k`, so the count above is at most
  `(e² |Λ| N / k²)^k`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

section

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ}

omit [Fintype Λ] in
theorem countVec_eq_cnt (t : Fin N → Λ) : countVec t = cnt t := by
  funext a; rfl

/-- The weight of a word is the reciprocal of the number of words of its type. -/
theorem word_weight_eq (t : Fin N → Λ) :
    (∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ) =
      1 / ((univ : Finset (Fin N → Λ)).filter fun t' => cnt t' = cnt t).card := by
  have h := card_fiber_mul_prod t
  simp only [countVec_eq_cnt] at h
  have hmem : t ∈ (univ : Finset (Fin N → Λ)).filter fun t' => cnt t' = cnt t :=
    mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hF : (0 : ℝ) < ((univ : Finset (Fin N → Λ)).filter fun t' => cnt t' = cnt t).card := by
    exact_mod_cast card_pos.mpr ⟨t, hmem⟩
  have h' : (((univ : Finset (Fin N → Λ)).filter fun t' => cnt t' = cnt t).card : ℝ) *
      (∏ a, ((cnt t a).factorial : ℝ)) = N.factorial := by
    exact_mod_cast h
  have hN : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [div_eq_div_iff hN.ne' hF.ne', one_mul, ← h', mul_comm]

/-- Every count vector summing to `N` is the type of a word. -/
theorem exists_word_cnt (c : Λ → ℕ) (hc : ∑ a, c a = N) : ∃ t : Fin N → Λ, cnt t = c := by
  set m : Multiset Λ := ∑ a, Multiset.replicate (c a) a with hm
  have hcount : ∀ a, Multiset.count a m = c a := by
    intro a
    simp [hm, Multiset.count_sum', Multiset.count_replicate]
  have hcard : Multiset.card m = N := by
    rw [hm, Multiset.card_sum]
    simp [hc]
  have hL : m.toList.length = N := by rw [Multiset.length_toList, hcard]
  subst hL
  refine ⟨m.toList.get, ?_⟩
  funext a
  rw [← countVec_eq_cnt, countVec_eq_count]
  change Multiset.count a (Multiset.map m.toList.get univ.val) = c a
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList, hcount]

theorem image_cnt_eq :
    (univ : Finset (Fin N → Λ)).image (fun t => cnt t) = piAntidiag univ N := by
  ext c
  simp only [mem_image, mem_univ, true_and, mem_piAntidiag, implies_true, and_true]
  constructor
  · rintro ⟨t, rfl⟩; exact sum_cnt t
  · intro hc; exact exists_word_cnt c hc

/-- **Words grouped by type.** -/
theorem sum_words_eq_sum_types (f : (Λ → ℕ) → ℝ) :
    ∑ t : Fin N → Λ, (∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ) * f (cnt t) =
      ∑ c ∈ piAntidiag univ N, f c := by
  rw [← image_cnt_eq, ← sum_fiberwise_of_maps_to (g := fun t => cnt t)
    (t := (univ : Finset (Fin N → Λ)).image (fun t => cnt t))
    (fun t ht => mem_image_of_mem _ ht)]
  refine sum_congr rfl fun c hc => ?_
  have hne : ((univ : Finset (Fin N → Λ)).filter fun t => cnt t = c).Nonempty := by
    obtain ⟨t, _, rfl⟩ := mem_image.mp hc
    exact ⟨t, by simp⟩
  have hterm : ∀ t ∈ (univ : Finset (Fin N → Λ)).filter (fun t => cnt t = c),
      (∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ) * f (cnt t) =
        1 / ((univ : Finset (Fin N → Λ)).filter fun t => cnt t = c).card * f c := by
    intro t ht
    rw [word_weight_eq, (mem_filter.mp ht).2]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < ((univ : Finset (Fin N → Λ)).filter fun t => cnt t = c).card := by
    exact_mod_cast hne.card_pos
  field_simp

/-! ### Count vectors with a given support -/

theorem choose_sym_le {N k : ℕ} (hk : k ≤ N) : (k + (N - k) - 1).choose (N - k) ≤ N.choose k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rcases N with _ | N
    · simp
    · simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h1 : j + 1 + (M + 1 - (j + 1)) - 1 = j + (M - j) := by omega
    have h2 : M + 1 - (j + 1) = M - j := by omega
    rw [h1, h2, ← Nat.choose_symm_add, show j + (M - j) = M by omega, Nat.choose_succ_succ']
    omega

/-- The multiset of excesses `c_a - 1` over the support. -/
def excessMs (S : Finset Λ) (c : Λ → ℕ) : Multiset S :=
  ∑ a : S, Multiset.replicate (c a - 1) a

omit [Fintype Λ] in
theorem count_excessMs (S : Finset Λ) (c : Λ → ℕ) (b : S) :
    Multiset.count b (excessMs S c) = c b - 1 := by
  simp [excessMs, Multiset.count_sum', Multiset.count_replicate]

omit [DecidableEq Λ] in
theorem card_excessMs (S : Finset Λ) (c : Λ → ℕ) (h1 : ∀ a ∈ S, 1 ≤ c a)
    (h0 : ∀ a ∉ S, c a = 0) : Multiset.card (excessMs S c) + S.card = ∑ a, c a := by
  classical
  rw [excessMs, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  have hS : ∑ a, c a = ∑ a ∈ S, c a :=
    (sum_subset (subset_univ S) (fun a _ ha => h0 a ha)).symm
  rw [hS, ← sum_coe_sort S c]
  have : S.card = ∑ _a : S, 1 := by simp
  rw [this, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have := h1 a a.property
  omega

/-- Count vectors with support exactly `S`. -/
theorem card_types_supp_eq_le (S : Finset Λ) :
    ((piAntidiag univ N).filter fun c : Λ → ℕ => univ.filter (fun a => c a ≠ 0) = S).card ≤
      N.choose S.card := by
  set F := (piAntidiag univ N).filter fun c : Λ → ℕ => univ.filter (fun a => c a ≠ 0) = S
  have hprop : ∀ c ∈ F, (∀ a ∈ S, 1 ≤ c a) ∧ (∀ a ∉ S, c a = 0) ∧ ∑ a, c a = N := by
    intro c hc
    simp only [F, mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hc
    obtain ⟨hsum, hsupp⟩ := hc
    refine ⟨fun a ha => ?_, fun a ha => ?_, hsum⟩
    · rw [← hsupp] at ha
      simp only [mem_filter, mem_univ, true_and] at ha
      omega
    · rw [← hsupp] at ha
      simp only [mem_filter, mem_univ, true_and, not_not] at ha
      exact ha
  rcases F.eq_empty_or_nonempty with hF | ⟨c0, hc0⟩
  · rw [hF, card_empty]; exact Nat.zero_le _
  obtain ⟨h1, h0, hsum⟩ := hprop c0 hc0
  have hkN : S.card ≤ N := by
    have := card_excessMs S c0 h1 h0
    omega
  set T : Finset (Multiset S) :=
    (univ : Finset (Sym S (N - S.card))).image (fun s : Sym S (N - S.card) => (s : Multiset S))
  have hmaps : ∀ c ∈ F, excessMs S c ∈ T := by
    intro c hc
    obtain ⟨h1, h0, hsum⟩ := hprop c hc
    have hcard : Multiset.card (excessMs S c) = N - S.card := by
      have := card_excessMs S c h1 h0
      omega
    exact mem_image.mpr ⟨(⟨excessMs S c, hcard⟩ : Sym S (N - S.card)), mem_univ _, rfl⟩
  have hinj : Set.InjOn (excessMs S) F := by
    intro c1 hc1 c2 hc2 heq
    obtain ⟨h11, h10, _⟩ := hprop c1 hc1
    obtain ⟨h21, h20, _⟩ := hprop c2 hc2
    funext a
    by_cases ha : a ∈ S
    · have := congrArg (Multiset.count (⟨a, ha⟩ : S)) heq
      rw [count_excessMs, count_excessMs] at this
      have := h11 a ha
      have := h21 a ha
      simp only at *
      omega
    · rw [h10 a ha, h20 a ha]
  calc F.card ≤ T.card := card_le_card_of_injOn _ hmaps hinj
    _ ≤ (univ : Finset (Sym S (N - S.card))).card := card_image_le
    _ = (S.card + (N - S.card) - 1).choose (N - S.card) := by
        rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]
    _ ≤ N.choose S.card := choose_sym_le hkN

omit [DecidableEq Λ] in
theorem card_supp_le_sum (c : Λ → ℕ) : (univ.filter fun a => c a ≠ 0).card ≤ ∑ a, c a :=
  calc (univ.filter fun a => c a ≠ 0).card = ∑ _a ∈ univ.filter (fun a => c a ≠ 0), 1 :=
        card_eq_sum_ones _
    _ ≤ ∑ a ∈ univ.filter (fun a => c a ≠ 0), c a :=
        sum_le_sum fun _ ha => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp ha).2
    _ ≤ ∑ a, c a := sum_le_sum_of_subset (filter_subset _ _)

/-- Count vectors with support size `k`. -/
theorem card_types_supp_le (k : ℕ) :
    ((piAntidiag univ N).filter fun c : Λ → ℕ =>
      (univ.filter fun a => c a ≠ 0).card = k).card ≤ (Fintype.card Λ).choose k * N.choose k := by
  rw [card_eq_sum_card_fiberwise (f := fun c : Λ → ℕ => univ.filter fun a => c a ≠ 0)
    (t := powersetCard k univ) (fun c hc => by
      simp only [Finset.mem_coe, mem_powersetCard] at hc ⊢
      exact ⟨subset_univ _, (mem_filter.mp hc).2⟩)]
  calc _ ≤ ∑ _S ∈ powersetCard k (univ : Finset Λ), N.choose k := by
        refine sum_le_sum fun S hS => ?_
        have hSk := (mem_powersetCard.mp hS).2
        rw [← hSk]
        refine (card_le_card fun c hc => ?_).trans (card_types_supp_eq_le S)
        simp only [mem_filter] at hc ⊢
        exact ⟨hc.1.1, hc.2⟩
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]

theorem card_types_supp_le_real (k : ℕ) :
    (((piAntidiag univ N).filter fun c : Λ → ℕ =>
      (univ.filter fun a => c a ≠ 0).card = k).card : ℝ) ≤
      ((Fintype.card Λ : ℝ) * N) ^ k / ((k.factorial : ℝ) ^ 2) := by
  calc _ ≤ (((Fintype.card Λ).choose k * N.choose k : ℕ) : ℝ) := by
        exact_mod_cast card_types_supp_le k
    _ = ((Fintype.card Λ).choose k : ℝ) * (N.choose k : ℝ) := by push_cast; ring
    _ ≤ ((Fintype.card Λ : ℝ) ^ k / k.factorial) * ((N : ℝ) ^ k / k.factorial) :=
        mul_le_mul (Nat.choose_le_pow_div k _) (Nat.choose_le_pow_div k _) (by positivity)
          (by positivity)
    _ = _ := by ring

/-- **Words weighted by type, by support size.** -/
theorem sum_words_supp_le (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑ t : Fin N → Λ, (∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ) *
        g (univ.filter fun a => cnt t a ≠ 0).card ≤
      ∑ k ∈ range (N + 1), ((Fintype.card Λ : ℝ) * N) ^ k / ((k.factorial : ℝ) ^ 2) * g k := by
  refine (sum_words_eq_sum_types (fun c => g (univ.filter fun a => c a ≠ 0).card)).trans_le ?_
  rw [← sum_fiberwise_of_maps_to (g := fun c : Λ → ℕ => (univ.filter fun a => c a ≠ 0).card)
    (t := range (N + 1)) (fun c hc => by
      rw [mem_range, Nat.lt_succ_iff]
      have := (mem_piAntidiag.mp hc).1
      exact (card_supp_le_sum c).trans (le_of_eq this))]
  refine sum_le_sum fun k _ => ?_
  rw [sum_congr rfl (fun c hc => by rw [(mem_filter.mp hc).2]), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_types_supp_le_real k) (hg k)

/-- The same bound for the words satisfying a predicate. -/
theorem sum_words_filter_supp_le (P : (Fin N → Λ) → Prop) [DecidablePred P] (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) :
    ∑ t ∈ univ.filter P, (∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ) *
        g (univ.filter fun a => cnt t a ≠ 0).card ≤
      ∑ k ∈ range (N + 1), ((Fintype.card Λ : ℝ) * N) ^ k / ((k.factorial : ℝ) ^ 2) * g k :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun t _ _ => mul_nonneg (by positivity) (hg _))).trans (sum_words_supp_le g hg)

end

/-! ### `k! ≥ (k/e)^k` -/

theorem factorial_ge_pow_div_exp (k : ℕ) : ((k : ℝ) / Real.exp 1) ^ k ≤ k.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hf] at h
  rw [div_pow, ← Real.exp_natCast_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
  rw [mul_comm]
  exact h

theorem types_bound_le_exp (M N k : ℕ) (hk : 1 ≤ k) :
    ((M : ℝ) * N) ^ k / ((k.factorial : ℝ) ^ 2) ≤ (Real.exp 2 * M * N / (k : ℝ) ^ 2) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have he : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul]; norm_num
  calc ((M : ℝ) * N) ^ k / ((k.factorial : ℝ) ^ 2)
      ≤ ((M : ℝ) * N) ^ k / ((((k : ℝ) / Real.exp 1) ^ k) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hpos.le (factorial_ge_pow_div_exp k) 2)
    _ = (Real.exp 2 * M * N / (k : ℝ) ^ 2) ^ k := by
        have he0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hk0 : (k : ℝ) ≠ 0 := hk'.ne'
        rw [he, div_pow, div_pow, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm k 2]
        field_simp
        rw [mul_pow, ← pow_mul]
        ring

end SharpSingularity
