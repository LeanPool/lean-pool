/-
Copyright (c) 2026 Christophe Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christophe Vuong
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Cut sums of an array, from a few random columns

Let `B` be a real array on `X ^ k` and let `S i` be sets of indices. To make the sum of `B` over
the box `∏ S i` large, the best choice of `S i`, once the others are fixed, is the set of the
indices whose slice has a positive sum. A random set `Q` of `p` positions in the slice is enough to
guess the sign, up to an error `|X| ^ (k / 2) ‖B‖ / √p` on average, where `‖B‖` is the Euclidean
norm.

Applied to the `k` coordinates in turn, this bounds the sum over any box by an average of maxima
over the subsets of `k` random sets. These are Lemmas 6 and 7 of Alon, Fernandez de la Vega, Kannan
and Karpinski, in expectation, with the constant `k`.

## Main definitions

* `boxSum B S`: the sum of `B` over the box `S`.
* `posSlices B i R`: the indices `z` such that the sum of `B` over the positions of `R`, in the
  slice where the coordinate `i` is `z`, is positive.

## Main results

* `expect_sq_sum_sub_le`: the variance of a sum over a random set of `p` elements.
* `sum_sum_le_expect_add`: the inequality for a matrix.
* `boxSum_le_expect_sup'_add`: the inequality with the maxima.

## References

* N. Alon, W. Fernandez de la Vega, R. Kannan, M. Karpinski, *Random sampling and approximation of
  MAX-CSP problems*, Proc. 34th ACM STOC (2002), 232-239, doi:10.1145/509907.509945, Lemmas 6
  and 7 of this version. The statements here are variants, in expectation and with the constant
  `k`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace HypergraphLimits

section RandomSet

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {p : ℕ}

omit [DecidableEq Y] in
theorem nonempty_subtype_card_eq (hp : p ≤ Fintype.card Y) : Nonempty {Q : Finset Y // #Q = p} :=
  let ⟨Q, _, hQ⟩ := exists_subset_card_eq (s := (univ : Finset Y)) (n := p) (by rwa [card_univ])
  ⟨⟨Q, hQ⟩⟩

/-- A random set of `p` elements contains a given element with probability `p / |Y|`. -/
theorem card_mul_expect_mem (y : Y) :
    (Fintype.card Y : ℝ) * 𝔼 Q : {Q : Finset Y // #Q = p}, (if y ∈ Q.val then (1 : ℝ) else 0) =
      p * 𝔼 _Q : {Q : Finset Y // #Q = p}, (1 : ℝ) := by
  have hsymm : ∀ w : Y, 𝔼 Q : {Q : Finset Y // #Q = p}, (if w ∈ Q.val then (1 : ℝ) else 0) =
      𝔼 Q : {Q : Finset Y // #Q = p}, (if y ∈ Q.val then (1 : ℝ) else 0) := fun w => by
    refine Fintype.expect_equiv ((Equiv.swap w y).finsetCongr.subtypeEquiv fun Q => by simp) _ _
      fun Q => ?_
    simp [Finset.mem_map_equiv]
  calc _ = ∑ w : Y, 𝔼 Q : {Q : Finset Y // #Q = p}, (if w ∈ Q.val then (1 : ℝ) else 0) := by
        simp [hsymm]
    _ = 𝔼 Q : {Q : Finset Y // #Q = p}, ∑ w : Y, (if w ∈ Q.val then (1 : ℝ) else 0) :=
        (Finset.expect_sum_comm _ _ _).symm
    _ = _ := by
        rw [Finset.mul_expect]
        exact Finset.expect_congr rfl fun Q _ => by simp [Q.property]

/-- Two distinct elements are both in a random set of `p` elements with probability
`p (p - 1) / (|Y| (|Y| - 1))`. -/
theorem card_mul_expect_mem_mem {y y' : Y} (h : y ≠ y') :
    (Fintype.card Y * (Fintype.card Y - 1) : ℝ) *
      𝔼 Q : {Q : Finset Y // #Q = p}, (if y ∈ Q.val ∧ y' ∈ Q.val then (1 : ℝ) else 0) =
      p * (p - 1) * 𝔼 _Q : {Q : Finset Y // #Q = p}, (1 : ℝ) := by
  have hsymm : ∀ w ∈ (univ : Finset Y).offDiag,
      𝔼 Q : {Q : Finset Y // #Q = p}, (if w.1 ∈ Q.val ∧ w.2 ∈ Q.val then (1 : ℝ) else 0) =
      𝔼 Q : {Q : Finset Y // #Q = p}, (if y ∈ Q.val ∧ y' ∈ Q.val then (1 : ℝ) else 0) := by
    intro w hw
    have hw' : w.1 ≠ w.2 := (mem_offDiag.1 hw).2.2
    obtain ⟨σ, h1, h2⟩ : ∃ σ : Equiv.Perm Y, σ w.1 = y ∧ σ w.2 = y' := by
      refine ⟨(Equiv.swap w.1 y).trans (Equiv.swap (Equiv.swap w.1 y w.2) y'), ?_, by simp⟩
      have h3 : Equiv.swap w.1 y w.2 ≠ y := fun h4 => hw' <| by
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h4
        exact h4.symm
      simp [Equiv.swap_apply_of_ne_of_ne h3.symm h]
    refine Fintype.expect_equiv (σ.finsetCongr.subtypeEquiv fun Q => by simp) _ _ fun Q => ?_
    simp [← h1, ← h2]
  have hcard : ((#(univ : Finset Y).offDiag : ℕ) : ℝ) = Fintype.card Y * (Fintype.card Y - 1) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast [card_univ]
    ring
  calc _ = ∑ w ∈ (univ : Finset Y).offDiag,
        𝔼 Q : {Q : Finset Y // #Q = p}, (if w.1 ∈ Q.val ∧ w.2 ∈ Q.val then (1 : ℝ) else 0) := by
        rw [sum_congr rfl hsymm, sum_const, nsmul_eq_mul, hcard]
    _ = 𝔼 Q : {Q : Finset Y // #Q = p}, ∑ w ∈ (univ : Finset Y).offDiag,
          (if w.1 ∈ Q.val ∧ w.2 ∈ Q.val then (1 : ℝ) else 0) :=
        (Finset.expect_sum_comm _ _ _).symm
    _ = _ := by
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun Q _ => ?_
        have : ((univ : Finset Y).offDiag.filter fun w => w.1 ∈ Q.val ∧ w.2 ∈ Q.val) =
            Q.val.offDiag := by
          ext w
          simp only [mem_filter, mem_offDiag, mem_univ, true_and]
          tauto
        rw [← sum_filter, this, sum_const, offDiag_card, nsmul_eq_mul, mul_one, mul_one,
          Nat.cast_sub (Nat.le_mul_self _), Q.property]
        push_cast
        ring

omit [DecidableEq Y] in
/-- **Variance of a sum over a random set of `p` elements**: at most the one of `p` independent
elements. -/
theorem expect_sq_sum_sub_le (hp : p ≤ Fintype.card Y) (a : Y → ℝ) :
    𝔼 Q : {Q : Finset Y // #Q = p}, (∑ y ∈ Q.val, a y - p / Fintype.card Y * ∑ y, a y) ^ 2 ≤
      p / Fintype.card Y * ∑ y, a y ^ 2 := by
  classical
  have := nonempty_subtype_card_eq hp
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [Finset.eq_empty_of_isEmpty]
  have hN : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  set N : ℝ := ((Fintype.card Y : ℕ) : ℝ)
  set P : Y → ℝ := fun y =>
    𝔼 Q : {Q : Finset Y // #Q = p}, (if y ∈ Q.val then (1 : ℝ) else 0)
  have hP : ∀ y, P y = p / N := fun y => by
    have h := card_mul_expect_mem (p := p) y
    rw [Fintype.expect_const, mul_one] at h
    rw [eq_div_iff hN.ne', mul_comm]
    exact h
  have hPP : ∀ y y', y ≠ y' →
      𝔼 Q : {Q : Finset Y // #Q = p}, (if y ∈ Q.val ∧ y' ∈ Q.val then (1 : ℝ) else 0) =
        p * (p - 1) / (N * (N - 1)) := fun y y' h => by
    have h2 := card_mul_expect_mem_mem (p := p) h
    rw [Fintype.expect_const, mul_one] at h2
    have h3 : (1 : ℝ) < N := by
      have : Nontrivial Y := ⟨y, y', h⟩
      exact Nat.one_lt_cast.2 Fintype.one_lt_card
    have h4 : N * (N - 1) ≠ 0 := mul_ne_zero hN.ne' (by linarith)
    rw [eq_div_iff h4, mul_comm]
    exact h2
  set c : ℝ := p * (p - 1) / (N * (N - 1)) with hc
  have hsum : ∀ Q : {Q : Finset Y // #Q = p},
      ∑ y ∈ Q.val, a y = ∑ y, a y * if y ∈ Q.val then (1 : ℝ) else 0 := fun Q => by simp
  have h1 : 𝔼 Q : {Q : Finset Y // #Q = p}, ∑ y ∈ Q.val, a y = p / N * ∑ y, a y := by
    simp_rw [hsum]
    rw [Finset.expect_sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_expect, mul_comm]
    exact congrArg (· * a y) (hP y)
  have h2 : 𝔼 Q : {Q : Finset Y // #Q = p}, (∑ y ∈ Q.val, a y) ^ 2 =
      (p / N - c) * ∑ y, a y ^ 2 + c * (∑ y, a y) ^ 2 := by
    have hpt : ∀ Q : {Q : Finset Y // #Q = p}, (∑ y ∈ Q.val, a y) ^ 2 =
        ∑ y, ∑ y', a y * a y' * if y ∈ Q.val ∧ y' ∈ Q.val then (1 : ℝ) else 0 := fun Q => by
      rw [hsum, sq, sum_mul_sum]
      refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
      by_cases hy : y ∈ Q.val <;> by_cases hy' : y' ∈ Q.val <;> simp [hy, hy']
    simp_rw [hpt]
    rw [Finset.expect_sum_comm]
    have hterm : ∀ y y', 𝔼 Q : {Q : Finset Y // #Q = p},
        a y * a y' * (if y ∈ Q.val ∧ y' ∈ Q.val then (1 : ℝ) else 0) =
          c * (a y * a y') + if y = y' then (p / N - c) * a y ^ 2 else 0 := fun y y' => by
      rw [← Finset.mul_expect]
      split_ifs with h
      · subst h
        simp only [and_self]
        rw [show 𝔼 Q : {Q : Finset Y // #Q = p}, (if y ∈ Q.val then (1 : ℝ) else 0) = p / N from
          hP y]
        ring
      · rw [hPP y y' h]
        ring
    simp_rw [Finset.expect_sum_comm, hterm, sum_add_distrib, ← mul_sum, ← sum_mul]
    simp [← mul_sum]
    ring
  have hexp : 𝔼 Q : {Q : Finset Y // #Q = p}, (∑ y ∈ Q.val, a y - p / N * ∑ y, a y) ^ 2 =
      (p / N - c) * ∑ y, a y ^ 2 + (c - (p / N) ^ 2) * (∑ y, a y) ^ 2 := by
    have : ∀ Q : {Q : Finset Y // #Q = p}, (∑ y ∈ Q.val, a y - p / N * ∑ y, a y) ^ 2 =
        (∑ y ∈ Q.val, a y) ^ 2 - 2 * (p / N * ∑ y, a y) * ∑ y ∈ Q.val, a y +
          (p / N * ∑ y, a y) ^ 2 := fun Q => by ring
    simp_rw [this]
    rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect, h1, h2,
      Fintype.expect_const]
    ring
  have hpN : (p : ℝ) ≤ N := Nat.cast_le.2 hp
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 Fintype.card_pos
  have hc0 : 0 ≤ c := by
    refine div_nonneg ?_ (mul_nonneg hN.le (by linarith))
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h]
    · exact mul_nonneg (by positivity) (sub_nonneg.2 (by exact_mod_cast h))
  have hc1 : c ≤ (p / N) ^ 2 := by
    rcases hN1.eq_or_lt with h | h
    · rw [hc, ← h]
      simp
    · rw [hc, div_pow, div_le_div_iff₀ (mul_pos hN (by linarith)) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hN.le) (sub_nonneg.2 hpN)]
  rw [hexp]
  nlinarith [mul_nonneg hc0 (sum_nonneg fun y (_ : y ∈ univ) => sq_nonneg (a y)),
    mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg (∑ y, a y))]

omit [DecidableEq Y] in
/-- A random set of `p` elements guesses the sign of a sum `A`: the loss is at most
`√(|Y| / p * ∑ a²)` on average. -/
theorem max_sum_zero_le_expect_add (hp0 : 0 < p) (hp : p ≤ Fintype.card Y) (a : Y → ℝ) :
    max (∑ y, a y) 0 ≤ 𝔼 Q : {Q : Finset Y // #Q = p},
      (if 0 < ∑ y ∈ Q.val, a y then ∑ y, a y else 0) +
        √(Fintype.card Y / p * ∑ y, a y ^ 2) := by
  classical
  have := nonempty_subtype_card_eq hp
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hN : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hp0.trans_le hp
  set N : ℝ := ((Fintype.card Y : ℕ) : ℝ)
  set A := ∑ y, a y
  set r : ℝ := p / N with hr
  have hr0 : 0 < r := div_pos hp0' hN
  have hpt : ∀ Q : {Q : Finset Y // #Q = p},
      r * (max A 0 - if 0 < ∑ y ∈ Q.val, a y then A else 0) ≤ |∑ y ∈ Q.val, a y - r * A| := by
    intro Q
    split_ifs with h
    · rcases le_total 0 A with hA | hA
      · simp [hA]
      · rw [max_eq_right hA]
        refine le_trans ?_ (le_abs_self _)
        linarith
    · rcases le_total 0 A with hA | hA
      · rw [max_eq_left hA]
        refine le_trans ?_ (neg_le_abs _)
        linarith
      · simp [hA]
  have hmean : 𝔼 Q : {Q : Finset Y // #Q = p}, |∑ y ∈ Q.val, a y - r * A| ≤
      √(r * ∑ y, a y ^ 2) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (expect_sq_sum_sub_le hp a))
    have hJ := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset {Q : Finset Y // #Q = p})
      (fun Q => |∑ y ∈ Q.val, a y - r * A|) fun _ => 1
    simpa using hJ
  have hexp := Finset.expect_le_expect fun Q (_ : Q ∈ univ) => hpt Q
  rw [← Finset.mul_expect, Finset.expect_sub_distrib, Fintype.expect_const] at hexp
  have hs : √(N / p * ∑ y, a y ^ 2) = √(r * ∑ y, a y ^ 2) / r := by
    rw [eq_div_iff hr0.ne', ← Real.sqrt_sq hr0.le, ← Real.sqrt_mul' _ (sq_nonneg r),
      Real.sqrt_sq hr0.le]
    congr 1
    rw [hr]
    field_simp
  rw [hs, ← sub_le_iff_le_add', le_div_iff₀ hr0, mul_comm]
  exact hexp.trans hmean

/-- **Few random columns find the good rows.** For a matrix `B`, a set `S` of rows, a set `T` of
columns and a random set `Q` of `p` columns, the sum of `B` over `S × T` is at most the average of
its sum over `P × T`, where `P` is the set of the rows with a positive sum over `Q ∩ T`, up to
`√(|Z| |Y| / p) ‖B‖`. This is Lemma 6 of Alon, Fernandez de la Vega, Kannan and Karpinski. -/
theorem sum_sum_le_expect_add {Z : Type*} [Fintype Z] (hp0 : 0 < p) (hp : p ≤ Fintype.card Y)
    (B : Z → Y → ℝ) (S : Finset Z) (T : Finset Y) :
    ∑ z ∈ S, ∑ y ∈ T, B z y ≤
      𝔼 Q : {Q : Finset Y // #Q = p}, ∑ z with 0 < ∑ y ∈ Q.val ∩ T, B z y, ∑ y ∈ T, B z y +
        √(Fintype.card Z * Fintype.card Y / p) * √(∑ z, ∑ y, B z y ^ 2) := by
  have hT : ∀ z, ∑ y, (if y ∈ T then B z y else 0) = ∑ y ∈ T, B z y := fun z => by simp
  have hrow : ∀ z, max (∑ y ∈ T, B z y) 0 ≤ 𝔼 Q : {Q : Finset Y // #Q = p},
      (if 0 < ∑ y ∈ Q.val ∩ T, B z y then ∑ y ∈ T, B z y else 0) +
        √(Fintype.card Y / p) * √(∑ y, B z y ^ 2) := fun z => by
    have h := max_sum_zero_le_expect_add hp0 hp fun y => if y ∈ T then B z y else 0
    simp only [hT, sum_ite_mem] at h
    refine h.trans (add_le_add_right ?_ _)
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity))
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (B z y)
  have hCS : ∑ z, √(∑ y, B z y ^ 2) ≤ √(Fintype.card Z) * √(∑ z, ∑ y, B z y ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := univ)).trans_eq ?_)
    rw [card_univ]
    congr 1
    exact sum_congr rfl fun z _ => Real.sq_sqrt (by positivity)
  calc ∑ z ∈ S, ∑ y ∈ T, B z y ≤ ∑ z ∈ S, max (∑ y ∈ T, B z y) 0 :=
        sum_le_sum fun z _ => le_max_left _ _
    _ ≤ ∑ z, max (∑ y ∈ T, B z y) 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) fun z _ _ => le_max_right _ _
    _ ≤ ∑ z, (𝔼 Q : {Q : Finset Y // #Q = p},
          (if 0 < ∑ y ∈ Q.val ∩ T, B z y then ∑ y ∈ T, B z y else 0) +
            √(Fintype.card Y / p) * √(∑ y, B z y ^ 2)) := sum_le_sum fun z _ => hrow z
    _ ≤ _ := by
        rw [sum_add_distrib, ← Finset.expect_sum_comm, ← mul_sum]
        simp_rw [sum_filter]
        refine add_le_add_right ((mul_le_mul_of_nonneg_left hCS (Real.sqrt_nonneg _)).trans_eq ?_) _
        rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
        congr 2
        ring

end RandomSet

/-- Drawing again one of finitely many independent variables does not change an average. -/
theorem expect_expect_update {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (i : ι) (g : (∀ i, β i) → ℝ) :
    𝔼 Q, 𝔼 q, g (Function.update Q i q) = 𝔼 Q, g Q := by
  let e : (∀ i, β i) × β i ≃ (∀ i, β i) × β i :=
    { toFun := fun x => (Function.update x.1 i x.2, x.1 i)
      invFun := fun x => (Function.update x.1 i x.2, x.1 i)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  calc _ = 𝔼 x : (∀ i, β i) × β i, g (e x).1 := by
        rw [← univ_product_univ, expect_product]
        rfl
    _ = 𝔼 x : (∀ i, β i) × β i, g x.1 := Fintype.expect_equiv e _ _ fun _ => rfl
    _ = _ := by
        rw [← univ_product_univ, expect_product]
        simp

section Box

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of an array over a box. -/
def boxSum (B : (ι → X) → ℝ) (S : ι → Finset X) : ℝ := ∑ v ∈ Fintype.piFinset S, B v

theorem boxSum_eq_sum_mul_prod [Fintype X] [DecidableEq X] (B : (ι → X) → ℝ) (S : ι → Finset X) :
    boxSum B S = ∑ v, B v * ∏ i, if v i ∈ S i then (1 : ℝ) else 0 := by
  simp only [prod_ite_zero, prod_const_one, mem_univ, true_imp_iff, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, boxSum]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  simp

theorem boxSum_neg (B : (ι → X) → ℝ) (S : ι → Finset X) :
    boxSum (fun v => -B v) S = -boxSum B S := sum_neg_distrib _

variable [Fintype X]

/-- The indices `z` such that the sum of `B` over the positions of `R`, in the slice where the
coordinate `i` is `z`, is positive. -/
noncomputable def posSlices (B : (ι → X) → ℝ) (i : ι) (R : Finset ({j // j ≠ i} → X)) : Finset X :=
  {z | 0 < ∑ y ∈ R, B ((Equiv.funSplitAt i X).symm (z, y))}

omit [Fintype X] in
theorem boxSum_eq_sum_sum (B : (ι → X) → ℝ) (S : ι → Finset X) (i : ι) :
    boxSum B S = ∑ z ∈ S i, ∑ y ∈ Fintype.piFinset fun j : {j // j ≠ i} => S j,
      B ((Equiv.funSplitAt i X).symm (z, y)) := by
  rw [boxSum, ← sum_product']
  refine sum_equiv (Equiv.funSplitAt i X) (fun v => ?_) fun v _ =>
    congrArg B ((Equiv.funSplitAt i X).symm_apply_apply v).symm
  simp only [Fintype.mem_piFinset, mem_product, Equiv.funSplitAt_apply]
  refine ⟨fun h => ⟨h i, fun j => h j⟩, fun h j => ?_⟩
  by_cases hj : j = i
  · exact hj ▸ h.1
  · exact h.2 ⟨j, hj⟩

/-- Weights in `[0, 1]` do no better than sets. -/
theorem exists_sum_mul_prod_le_boxSum (B : (ι → X) → ℝ) (w : ι → X → ℝ)
    (hw : ∀ i z, w i z ∈ Set.Icc (0 : ℝ) 1) : ∃ S, ∑ v, B v * ∏ i, w i (v i) ≤ boxSum B S := by
  classical
  have main : ∀ A : Finset ι, ∃ S : ι → Finset X, ∑ v, B v * ∏ i, w i (v i) ≤
      ∑ v, B v * ∏ i, if i ∈ A then (if v i ∈ S i then (1 : ℝ) else 0) else w i (v i) := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp⟩
    | insert i A hi ih =>
      obtain ⟨S, hS⟩ := ih
      -- the sum is linear in the weights of the coordinate `i`
      let c : X → ℝ := fun z => ∑ v with v i = z, B v *
        ∏ j ∈ univ.erase i, if j ∈ A then (if v j ∈ S j then (1 : ℝ) else 0) else w j (v j)
      have hlin : ∀ g : ι → X → ℝ, (∀ j ≠ i, ∀ z, g j z =
          if j ∈ A then (if z ∈ S j then (1 : ℝ) else 0) else w j z) →
          ∑ v, B v * ∏ j, g j (v j) = ∑ z, c z * g i z := by
        intro g hg
        rw [← sum_fiberwise univ fun v : ι → X => v i]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun v hv => ?_
        rw [← mul_prod_erase univ _ (mem_univ i), (mem_filter.1 hv).2, mul_assoc, mul_comm (g i z)]
        congr 2
        exact prod_congr rfl fun j hj => hg j (ne_of_mem_erase hj) _
      refine ⟨Function.update S i ({z | 0 < c z} : Finset X), hS.trans ?_⟩
      rw [hlin (fun j z => if j ∈ A then (if z ∈ S j then (1 : ℝ) else 0) else w j z)
          fun _ _ _ => rfl,
        hlin (fun j z => if j ∈ insert i A then
          (if z ∈ Function.update S i ({z | 0 < c z} : Finset X) j then (1 : ℝ) else 0) else w j z)
          fun j hj z => by simp [hj]]
      refine sum_le_sum fun z _ => ?_
      simp only [hi, ite_false, mem_insert_self, ite_true, Function.update_self,
        mem_filter, mem_univ, true_and]
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (hw i z).2 h.le
      · rw [mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (hw i z).1
  obtain ⟨S, hS⟩ := main univ
  exact ⟨S, by simpa [boxSum_eq_sum_mul_prod] using hS⟩

variable [DecidableEq X] {p : ℕ}

/-- One coordinate of a box, replaced with the help of `p` random positions. -/
theorem boxSum_le_expect_update_add (B : (ι → X) → ℝ) (S : ι → Finset X) (i : ι) (hp0 : 0 < p)
    (hp : p ≤ Fintype.card ({j // j ≠ i} → X)) :
    boxSum B S ≤ 𝔼 Q : {Q : Finset ({j // j ≠ i} → X) // #Q = p},
      boxSum B (Function.update S i
        (posSlices B i (Q.val ∩ Fintype.piFinset fun j : {j // j ≠ i} => S j))) +
      √(Fintype.card (ι → X) / p) * √(∑ v, B v ^ 2) := by
  have h := sum_sum_le_expect_add hp0 hp (fun z y => B ((Equiv.funSplitAt i X).symm (z, y)))
    (S i) (Fintype.piFinset fun j : {j // j ≠ i} => S j)
  have hcard : (Fintype.card X : ℝ) * Fintype.card ({j // j ≠ i} → X) = Fintype.card (ι → X) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i X), Fintype.card_prod, Nat.cast_mul]
  have hsq : ∑ z, ∑ y, B ((Equiv.funSplitAt i X).symm (z, y)) ^ 2 = ∑ v, B v ^ 2 := by
    rw [← sum_product', univ_product_univ]
    exact Fintype.sum_equiv (Equiv.funSplitAt i X).symm _ _ fun _ => rfl
  rw [hcard, hsq, ← boxSum_eq_sum_sum] at h
  refine h.trans_eq (congrArg (· + _) (Finset.expect_congr rfl fun Q _ => ?_))
  rw [boxSum_eq_sum_sum B _ i, Function.update_self]
  have : (fun j : {j // j ≠ i} => Function.update S i
      (posSlices B i (Q.val ∩ Fintype.piFinset fun j : {j // j ≠ i} => S j)) j) =
      fun j : {j // j ≠ i} => S j := funext fun j => Function.update_of_ne j.property _ _
  rw [this]
  rfl

theorem piFinset_powerset_nonempty {Y : ι → Type*}
    (Q : ∀ i, Finset (Y i)) : (Fintype.piFinset fun i => (Q i).powerset).Nonempty :=
  Fintype.piFinset_nonempty.2 fun i => powerset_nonempty (Q i)

/-- The box obtained when the coordinates of `A` are replaced by positive slices. -/
private noncomputable def mixedBox (B : (ι → X) → ℝ) (S : ι → Finset X) (A : Finset ι)
    (R : ∀ i : ι, Finset ({j // j ≠ i} → X)) (i : ι) : Finset X :=
  if i ∈ A then posSlices B i (R i) else S i

omit [Fintype ι] [DecidableEq X] in
private theorem update_mixedBox (B : (ι → X) → ℝ) (S : ι → Finset X) (A : Finset ι)
    (R : ∀ i : ι, Finset ({j // j ≠ i} → X)) (i : ι) (T : Finset ({j // j ≠ i} → X)) :
    Function.update (mixedBox B S A R) i (posSlices B i T) =
      mixedBox B S (insert i A) (Function.update R i T) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [mixedBox]
  · simp [mixedBox, hj]

/-- The largest sum over the boxes `mixedBox B S A R`, for `R i ⊆ Q i`. -/
private noncomputable def maxMixed (B : (ι → X) → ℝ) (S : ι → Finset X) (A : Finset ι)
    (Q : ∀ i : ι, {Q : Finset ({j // j ≠ i} → X) // #Q = p}) : ℝ :=
  (Fintype.piFinset fun i => (Q i).val.powerset).sup' (piFinset_powerset_nonempty _)
    fun R => boxSum B (mixedBox B S A R)

omit [DecidableEq X] in
private theorem maxMixed_le (B : (ι → X) → ℝ) (S : ι → Finset X) (A : Finset ι) (i : ι)
    (hp0 : 0 < p) (hp : p ≤ Fintype.card ({j // j ≠ i} → X))
    (Q : ∀ i : ι, {Q : Finset ({j // j ≠ i} → X) // #Q = p}) :
    maxMixed B S A Q ≤ 𝔼 q, maxMixed B S (insert i A) (Function.update Q i q) +
      √(Fintype.card (ι → X) / p) * √(∑ v, B v ^ 2) := by
  classical
  obtain ⟨R, hR, hM⟩ := exists_mem_eq_sup' (piFinset_powerset_nonempty fun i => (Q i).val)
    fun R => boxSum B (mixedBox B S A R)
  refine hM.trans_le ((boxSum_le_expect_update_add B _ i hp0 hp).trans
    (add_le_add_left (Finset.expect_le_expect fun q _ => ?_) _))
  rw [update_mixedBox]
  refine le_sup' (fun R => boxSum B (mixedBox B S (insert i A) R)) ?_
  rw [Fintype.mem_piFinset] at hR ⊢
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simpa [hj] using hR j

omit [DecidableEq X] in
/-- **The sum over any box, bounded by random maxima.** Draw for each coordinate `i` a set `Q i` of
`p` positions in the other coordinates. The sum of `B` over a box is at most the average of the
maximum, over the subsets `R i` of `Q i`, of the sum over the box of the `posSlices B i (R i)`,
up to `k √(|X| ^ k / p) ‖B‖`. This is Lemma 7 of Alon, Fernandez de la Vega, Kannan and
Karpinski. -/
theorem boxSum_le_expect_sup'_add (B : (ι → X) → ℝ) (S : ι → Finset X) (hp0 : 0 < p)
    (hp : ∀ i : ι, p ≤ Fintype.card ({j // j ≠ i} → X)) :
    boxSum B S ≤ 𝔼 Q : ∀ i : ι, {Q : Finset ({j // j ≠ i} → X) // #Q = p},
      (Fintype.piFinset fun i => (Q i).val.powerset).sup' (piFinset_powerset_nonempty _)
        (fun R => boxSum B fun i => posSlices B i (R i)) +
      Fintype.card ι * (√(Fintype.card (ι → X) / p) * √(∑ v, B v ^ 2)) := by
  classical
  have hne := fun i : ι => nonempty_subtype_card_eq (hp i)
  set err := √(Fintype.card (ι → X) / p) * √(∑ v, B v ^ 2)
  have main : ∀ A : Finset ι, boxSum B S ≤ 𝔼 Q, maxMixed (p := p) B S A Q + #A * err := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have h : ∀ R, mixedBox B S ∅ R = S := fun R => funext fun i => by simp [mixedBox]
      simp only [maxMixed, h, sup'_const, Fintype.expect_const, card_empty, Nat.cast_zero, zero_mul,
        add_zero, le_refl]
    | insert i A hi ih =>
      have h := Finset.expect_le_expect fun Q (_ : Q ∈ univ) => maxMixed_le B S A i hp0 (hp i) Q
      rw [Finset.expect_add_distrib, Fintype.expect_const, expect_expect_update] at h
      rw [card_insert_of_notMem hi]
      push_cast
      linarith
  have h : ∀ R, mixedBox B S univ R = fun i => posSlices B i (R i) := fun R =>
    funext fun i => by simp [mixedBox]
  have h' := main univ
  simp only [maxMixed, h, card_univ] at h'
  exact h'

omit [DecidableEq X] in
/-- The same inequality for an array with entries in `[-C, C]`: the error is `k C |X| ^ k / √p`. -/
theorem boxSum_le_expect_sup'_add_of_abs_le (B : (ι → X) → ℝ) {C : ℝ} (hB : ∀ v, |B v| ≤ C)
    (S : ι → Finset X) (hp0 : 0 < p) (hp : ∀ i : ι, p ≤ Fintype.card ({j // j ≠ i} → X)) :
    boxSum B S ≤ 𝔼 Q : ∀ i : ι, {Q : Finset ({j // j ≠ i} → X) // #Q = p},
      (Fintype.piFinset fun i => (Q i).val.powerset).sup' (piFinset_powerset_nonempty _)
        (fun R => boxSum B fun i => posSlices B i (R i)) +
      Fintype.card ι * (C * Fintype.card X ^ Fintype.card ι / √p) := by
  refine (boxSum_le_expect_sup'_add B S hp0 hp).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) _)
  rcases isEmpty_or_nonempty (ι → X) with h | ⟨⟨v₀⟩⟩
  · have hC : (Fintype.card X : ℝ) ^ Fintype.card ι = 0 := by
      rw [← Nat.cast_pow, ← Fintype.card_fun, Fintype.card_eq_zero, Nat.cast_zero]
    simp [hC]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hB v₀)
  have hN : (0 : ℝ) ≤ Fintype.card (ι → X) := Nat.cast_nonneg _
  have hsq : ∑ v, B v ^ 2 ≤ Fintype.card (ι → X) * C ^ 2 := by
    refine (sum_le_card_nsmul univ _ (C ^ 2) fun v _ => sq_le_sq' (abs_le.1 (hB v)).1
      (abs_le.1 (hB v)).2).trans_eq (by simp)
  calc √(Fintype.card (ι → X) / p) * √(∑ v, B v ^ 2)
      ≤ √(Fintype.card (ι → X) / p) * √(Fintype.card (ι → X) * C ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
    _ = C * Fintype.card (ι → X) / √p := by
        rw [Real.sqrt_div hN, Real.sqrt_mul hN, Real.sqrt_sq hC, div_mul_eq_mul_div, ← mul_assoc,
          Real.mul_self_sqrt hN, mul_comm C]
    _ = _ := by rw [Fintype.card_fun, Nat.cast_pow]

end Box

end HypergraphLimits
