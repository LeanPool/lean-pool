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

/-!
# The Kindler–Safra theorem: averaging weights

Scalar facts for `SoS.Derives.kindler_safra`.

* **Random sets of live coordinates.** A subset `K ⊆ O` has weight `p^{|K|} (1 - p)^{|O| - |K|}`
  (`SoS.KindlerSafra.weight`); the weights sum to `1` (`SoS.KindlerSafra.sum_weight`). For a set
  `S` with `1 ≤ r = |S ∩ O| ≤ d`, `α > 0`, `c ≥ 0`, and `p = α / (d (α + c))`,
  `∑_K w_K (α [|S ∩ K| = 1] - 2c [|S ∩ K| ≥ 2]) ≥ α² / (d (α + c))`
  (`SoS.KindlerSafra.le_sum_weight`): pointwise
  `α [j = 1] - 2c [j ≥ 2] ≥ α j - (α + c) (j² - j)`, and `E |S ∩ K| = r p`,
  `E |S ∩ K|² = r p + r (r - 1) p²`, so the average is at least
  `α r p - (α + c) r (r - 1) p² = α² r (d - r + 1) / (d² (α + c))`.
-/

@[expose] public section

namespace SoS

namespace KindlerSafra

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The weight `p^{|K|} (1 - p)^{|O| - |K|}` of a subset `K ⊆ O`. -/
noncomputable def weight (O K : Finset ι) (p : ℝ) : ℝ := p ^ K.card * (1 - p) ^ (O.card - K.card)

omit [DecidableEq ι] in
/-- The weights are nonnegative for `0 ≤ p ≤ 1`. -/
theorem weight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (O K : Finset ι) :
    0 ≤ weight O K p :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

omit [DecidableEq ι] in
/-- The weights of the subsets of `O` sum to `1`. -/
theorem sum_weight (O : Finset ι) (p : ℝ) : ∑ K ∈ O.powerset, weight O K p = 1 := by
  rw [show ∑ K ∈ O.powerset, weight O K p = (p + (1 - p)) ^ O.card from
    sum_pow_mul_eq_add_pow p (1 - p) O]
  simp

/-- `∑_{K ⊆ O} w_K [P ⊆ K] = p^{|P|}` for `P ⊆ O`. -/
private lemma sum_weight_mul_ite_subset {O P : Finset ι} (hP : P ⊆ O) (p : ℝ) :
    ∑ K ∈ O.powerset, weight O K p * (if P ⊆ K then 1 else 0) = p ^ P.card := by
  have hl : ∏ l ∈ O, (p + if l ∈ P then (0 : ℝ) else 1 - p) = p ^ P.card := by
    have : ∀ l ∈ O, (p + if l ∈ P then (0 : ℝ) else 1 - p) = if l ∈ P then p else 1 := by
      intro l _; split_ifs <;> ring
    rw [prod_congr rfl this, prod_ite_mem, inter_eq_right.mpr hP, prod_const]
  rw [← hl, prod_add]
  refine sum_congr rfl fun K hK => ?_
  rw [mem_powerset] at hK
  rw [prod_const, weight]
  split_ifs with hPK
  · have : ∀ l ∈ O \ K, (if l ∈ P then (0 : ℝ) else 1 - p) = 1 - p := fun l hl =>
      ite_eq_right fun h => (mem_sdiff.mp hl).2 (hPK h)
    rw [mul_one, prod_congr rfl this, prod_const, card_sdiff_of_subset hK]
  · obtain ⟨l, hlP, hlK⟩ := not_subset.mp hPK
    rw [mul_zero, prod_eq_zero (f := fun l => if l ∈ P then (0 : ℝ) else 1 - p)
      (mem_sdiff.mpr ⟨hP hlP, hlK⟩) (ite_eq_left hlP), mul_zero]

private lemma sum_weight_mul_ite_mem {O : Finset ι} {i : ι} (hi : i ∈ O) (p : ℝ) :
    ∑ K ∈ O.powerset, weight O K p * (if i ∈ K then 1 else 0) = p := by
  have h := sum_weight_mul_ite_subset (singleton_subset_iff.mpr hi) p
  simp only [singleton_subset_iff, card_singleton, pow_one] at h
  exact h

private lemma sum_weight_mul_ite_mem_mul {O : Finset ι} {i i' : ι} (hi : i ∈ O) (hi' : i' ∈ O)
    (p : ℝ) :
    ∑ K ∈ O.powerset, weight O K p * ((if i ∈ K then 1 else 0) * (if i' ∈ K then 1 else 0)) =
      if i = i' then p else p ^ 2 := by
  have h := sum_weight_mul_ite_subset (insert_subset hi (singleton_subset_iff.mpr hi')) p
  have e : ∀ K ∈ O.powerset, weight O K p *
      ((if i ∈ K then (1 : ℝ) else 0) * (if i' ∈ K then 1 else 0)) =
        weight O K p * (if ({i, i'} : Finset ι) ⊆ K then 1 else 0) := by
    intro K _
    simp only [insert_subset_iff, singleton_subset_iff]
    split_ifs <;> simp_all
  rw [sum_congr rfl e, h]
  split_ifs with hii
  · subst hii; simp
  · rw [card_pair hii]

/-- Pointwise, `α [j = 1] - 2c [j ≥ 2] ≥ α j - (α + c) (j² - j)`. -/
private lemma pointwise_le (j : ℕ) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) :
    α * j - (α + c) * ((j : ℝ) ^ 2 - j) ≤
      α * (if j = 1 then 1 else 0) - 2 * c * (if 2 ≤ j then 1 else 0) := by
  rcases j with _ | _ | j
  · simp
  · simp
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    push_cast
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [mul_nonneg hα hj, mul_nonneg (mul_nonneg hα hj) hj, mul_nonneg hj hj,
      mul_nonneg hc hj, mul_nonneg (mul_nonneg hc hj) hj]

/-- `α r p - (α + c) r (r - 1) p² ≥ α² / (d (α + c))` for `p = α / (d (α + c))`. -/
private lemma bound_aux {α c d r : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (hd : 1 ≤ d) (hr1 : 1 ≤ r)
    (hrd : r ≤ d) :
    α ^ 2 / (d * (α + c)) ≤ (α + (α + c)) * (r * (α / (d * (α + c)))) -
      (α + c) * (r * (α / (d * (α + c))) + r * (r - 1) * (α / (d * (α + c))) ^ 2) := by
  have hc' : 0 < α + c := by linarith
  have hd0 : 0 < d := by linarith
  have key : (α + (α + c)) * (r * (α / (d * (α + c)))) -
      (α + c) * (r * (α / (d * (α + c))) + r * (r - 1) * (α / (d * (α + c))) ^ 2) -
        α ^ 2 / (d * (α + c)) =
      α ^ 2 / (d ^ 2 * (α + c)) * ((r - 1) * (d - r)) := by
    field_simp
    ring
  have : 0 ≤ α ^ 2 / (d ^ 2 * (α + c)) * ((r - 1) * (d - r)) :=
    mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  linarith

/-- **The averaged coefficient of a low set**: for `1 ≤ |S ∩ O| ≤ d`, `α > 0`, `c ≥ 0`, and
`p = α / (d (α + c))`, `∑_K w_K (α [|S ∩ K| = 1] - 2c [|S ∩ K| ≥ 2]) ≥ α² / (d (α + c))`. -/
theorem le_sum_weight {O S : Finset ι} {d : ℕ} (hd : 1 ≤ d) {α c : ℝ} (hα0 : 0 < α) (hc : 0 ≤ c)
    (hr1 : 1 ≤ (S ∩ O).card) (hrd : (S ∩ O).card ≤ d) :
    α ^ 2 / (d * (α + c)) ≤ ∑ K ∈ O.powerset, weight O K (α / (d * (α + c))) *
      (α * (if (S ∩ K).card = 1 then 1 else 0) -
        2 * c * (if 2 ≤ (S ∩ K).card then 1 else 0)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1' : (1 : ℝ) ≤ (S ∩ O).card := by exact_mod_cast hr1
  have hrd' : ((S ∩ O).card : ℝ) ≤ d := by exact_mod_cast hrd
  have hc0 : 0 < α + c := by linarith
  have hp0 : 0 ≤ α / (d * (α + c)) := by positivity
  have hp1 : α / (d * (α + c)) ≤ 1 := by
    rw [div_le_one₀ (by positivity)]
    nlinarith
  have hb := bound_aux hα0 hc hd' hr1' hrd'
  generalize α / (d * (α + c)) = p at hp0 hp1 hb ⊢
  have hj : ∀ K ∈ O.powerset,
      ((S ∩ K).card : ℝ) = ∑ i ∈ S ∩ O, if i ∈ K then (1 : ℝ) else 0 := by
    intro K hK
    rw [mem_powerset] at hK
    have e : S ∩ K = (S ∩ O).filter (· ∈ K) := by
      ext x
      simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨⟨h.1, hK h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [e, natCast_card_filter]
  have E1 : ∑ K ∈ O.powerset, weight O K p * ((S ∩ K).card : ℝ) = (S ∩ O).card * p := by
    have e : ∀ K ∈ O.powerset, weight O K p * ((S ∩ K).card : ℝ) =
        ∑ i ∈ S ∩ O, weight O K p * (if i ∈ K then 1 else 0) := by
      intro K hK
      rw [hj K hK, mul_sum]
    have e2 : ∀ i ∈ S ∩ O, ∑ K ∈ O.powerset, weight O K p * (if i ∈ K then 1 else 0) = p :=
      fun i hi => sum_weight_mul_ite_mem (mem_of_mem_inter_right hi) p
    rw [sum_congr rfl e, sum_comm, sum_congr rfl e2, sum_const, nsmul_eq_mul]
  have E2 : ∑ K ∈ O.powerset, weight O K p * ((S ∩ K).card : ℝ) ^ 2 =
      (S ∩ O).card * p + (S ∩ O).card * ((S ∩ O).card - 1) * p ^ 2 := by
    have e : ∀ K ∈ O.powerset, weight O K p * ((S ∩ K).card : ℝ) ^ 2 =
        ∑ i ∈ S ∩ O, ∑ i' ∈ S ∩ O,
          weight O K p * ((if i ∈ K then 1 else 0) * (if i' ∈ K then 1 else 0)) := by
      intro K hK
      rw [hj K hK, sq, sum_mul_sum]
      simp only [mul_sum]
    have e2 : ∀ i ∈ S ∩ O, ∑ i' ∈ S ∩ O, ∑ K ∈ O.powerset,
          weight O K p * ((if i ∈ K then 1 else 0) * (if i' ∈ K then 1 else 0)) =
        p + ((S ∩ O).card - 1) * p ^ 2 := by
      intro i hi
      have e3 : ∀ i' ∈ S ∩ O, ∑ K ∈ O.powerset,
          weight O K p * ((if i ∈ K then 1 else 0) * (if i' ∈ K then 1 else 0)) =
            p ^ 2 + (if i = i' then p - p ^ 2 else 0) := by
        intro i' hi'
        rw [sum_weight_mul_ite_mem_mul (mem_of_mem_inter_right hi) (mem_of_mem_inter_right hi')]
        split_ifs <;> ring
      rw [sum_congr rfl e3, sum_add_distrib, sum_const, sum_ite_eq, ite_eq_left hi, nsmul_eq_mul]
      ring
    calc ∑ K ∈ O.powerset, weight O K p * ((S ∩ K).card : ℝ) ^ 2
        = ∑ K ∈ O.powerset, ∑ i ∈ S ∩ O, ∑ i' ∈ S ∩ O,
            weight O K p * ((if i ∈ K then 1 else 0) * (if i' ∈ K then 1 else 0)) :=
          sum_congr rfl e
      _ = ∑ i ∈ S ∩ O, ∑ i' ∈ S ∩ O, ∑ K ∈ O.powerset,
            weight O K p * ((if i ∈ K then 1 else 0) * (if i' ∈ K then 1 else 0)) := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
      _ = ∑ i ∈ S ∩ O, (p + ((S ∩ O).card - 1) * p ^ 2) := sum_congr rfl e2
      _ = _ := by
          rw [sum_const, nsmul_eq_mul]
          ring
  have hsplit : ∑ K ∈ O.powerset, weight O K p * (α * (S ∩ K).card -
      (α + c) * (((S ∩ K).card : ℝ) ^ 2 - (S ∩ K).card)) =
      (α + (α + c)) * ∑ K ∈ O.powerset, weight O K p * ((S ∩ K).card : ℝ) -
        (α + c) * ∑ K ∈ O.powerset, weight O K p * ((S ∩ K).card : ℝ) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun K _ => by ring
  calc α ^ 2 / (d * (α + c))
      ≤ ∑ K ∈ O.powerset, weight O K p * (α * (S ∩ K).card -
          (α + c) * (((S ∩ K).card : ℝ) ^ 2 - (S ∩ K).card)) := by
        rw [hsplit, E1, E2]
        exact hb
    _ ≤ _ := sum_le_sum fun K _ =>
        mul_le_mul_of_nonneg_left (pointwise_le _ hα0.le hc) (weight_nonneg hp0 hp1 O K)

end KindlerSafra

end SoS
