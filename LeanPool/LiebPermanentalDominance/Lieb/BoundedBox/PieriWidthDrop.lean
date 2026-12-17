/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurWeyl
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Jucys–Murphy content eigenvalues, column positivity, and the `C_* = 20` estimate

This file proves the representation-theoretic core of the ordinary Pieri eigenvalue formula in `paper/paper.tex`, the sum-of-squares form of the column inequality, and the elementary identities and the numerical estimate of the
rectangle test at `C_* = 20`.

It does **not** prove the compressed matching-average identity
`e_p ∏_j (z + J_j) e_p = z^{\overline p} e_p F_z e_p`, the Pieri branching rule, the rational
identity in `paper/paper.tex`, the width-drop theorem in `paper/paper.tex` for normalized immanants, or the two-row
dominance theorem of James and Liebeck.

## Main definitions

* `Lieb.jucysMurphy`: the Jucys–Murphy element `J_j = ∑_{i < j} (i j)` of `ℂ[S_n]`.
* `Lieb.transpositionSum`, `Lieb.swapSum`, `Lieb.partialTranspositionSum`: the class sum
  `∑_{i < j} (i j) = ∑_j J_j`, the ordered-pair sum `∑_{a, b} (a b)`, and `∑_{j < m} J_j`.
* `Lieb.contentSum`: the content sum `∑_{x ∈ λ} c(x)` with `c(i, j) = j - i`.
* `Lieb.rectF`: the rectangle-test polynomials `F_{d,l}` in `paper/paper.tex`.

## Main results

* `Lieb.transpositionSum_mul_comm`: the transposition class sum is central.
* `Lieb.YoungTab.coeff_ysym_swap`: the coefficient of `(a b)` in a Young symmetrizer is
  `[same row] - [same column]`.
* `Lieb.transpositionSum_mul_of_mem_spechtSpace`, `Lieb.transpositionSum_mul_centralIdempotent`:
  the class sum of transpositions acts on `V^λ` by the content sum (Frobenius–Jucys).
* `Lieb.blockLeftAlg_transpositionSum`, `Lieb.jucysMurphy_eq_sub`: `J_m` is the difference of the
  embedded class sums of `S_{m+1}` and `S_m`.
* `Lieb.jucysMurphy_mul_eq_smul`: on a vector in the `β`-isotypic part for `S_m` and the
  `γ`-isotypic part for `S_{m+1}`, `J_m` acts by `c(γ) - c(β)`.
* `Lieb.prod_jucysMurphy_mul_eq_smul`, `Lieb.prod_content_sub_eq_prod_sdiff`: on a
  Gelfand–Tsetlin vector for a chain `β = β_t ⊂ ⋯ ⊂ β_{t+p} = ν` adding one cell at a time,
  `∏_{j=t}^{t+p-1} (z + J_j)` acts by `∏_{x ∈ ν/β} (z + c(x))`, the numerator in `paper/paper.tex`.
* `Lieb.sum_star_mul_partialSwap_eq_sum_norm_sq`, `Lieb.sum_star_mul_partialSwap_nonneg`:
  the partial-swap overlap of a product tensor is a sum of squared moduli.
* `Lieb.mul_risingProd_eq`, `Lieb.rectF_degree_raise`, `Lieb.sub_mul_inv_fallingProd`: the
  expansion, degree-raising, and reciprocal falling factorial identities in `paper/paper.tex`.
* `Lieb.widthDrop_bracket_lt_one`, `Lieb.widthDrop_bracket_pow_lt_one`: the final estimate
  `[4e(2C + 1)(4/(C - 6))^5]^r < 1` for `C ≥ 20` and `r ≥ 1`.
-/

public section

namespace Lieb

open Equiv MonoidAlgebra

/-! ### Jucys–Murphy elements and the transposition class sum -/

/-- The Jucys–Murphy element `J_j = ∑_{i < j} (i j)` of `ℂ[S_n]`. -/
@[expose] noncomputable def jucysMurphy (n : ℕ) (j : Fin n) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  ∑ i ∈ Finset.univ.filter (· < j), MonoidAlgebra.single (Equiv.swap i j) 1

/-- The class sum of transpositions `∑_{i < j} (i j) = ∑_j J_j` of `ℂ[S_n]`. -/
@[expose] noncomputable def transpositionSum (n : ℕ) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  ∑ j, jucysMurphy n j

/-- The sum `∑_{a, b} (a b)` over all ordered pairs, including the `n` diagonal terms `(a a) = 1`. -/
@[expose] noncomputable def swapSum (n : ℕ) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  ∑ a : Fin n, ∑ b : Fin n, MonoidAlgebra.single (Equiv.swap a b) 1

variable {n : ℕ}

theorem swapSum_eq : swapSum n = (2 : ℂ) • transpositionSum n + (n : ℂ) • 1 := by
  set f : Fin n → Fin n → MonoidAlgebra ℂ (Perm (Fin n)) :=
    fun a b => MonoidAlgebra.single (Equiv.swap a b) 1 with hf
  have hsymm : ∀ a b, f a b = f b a := fun a b => by
    change single (swap a b) (1 : ℂ) = single (swap b a) 1
    rw [swap_comm]
  have hsplit : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f a b else 0) +
      (if a = b then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hT : ∑ a, ∑ b, (if a < b then f a b else 0) = transpositionSum n := by
    rw [Finset.sum_comm, transpositionSum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [jucysMurphy, Finset.sum_filter]
  have hT' : ∑ a, ∑ b, (if b < a then f a b else 0) = transpositionSum n := by
    rw [← hT, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsymm]
  have hD : ∑ a, ∑ b, (if a = b then f a b else 0) = (n : ℂ) • 1 := by
    have h1 : ∀ a, f a a = 1 := fun a => by
      change single (swap a a) (1 : ℂ) = 1
      rw [swap_self]
      rfl
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  change ∑ a, ∑ b, f a b = _
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplit a b]
  simp only [Finset.sum_add_distrib]
  rw [hT, hT', hD, two_smul]

theorem single_mul_swapSum_mul_single (σ : Perm (Fin n)) :
    single σ (1 : ℂ) * swapSum n * single σ⁻¹ 1 = swapSum n := by
  rw [swapSum, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, single_mul_single, mul_one, ← swap_apply_apply]
  exact Fintype.sum_equiv σ _ _ fun a => Fintype.sum_equiv σ _ _ fun b => rfl

theorem swapSum_mul_comm (x : MonoidAlgebra ℂ (Perm (Fin n))) :
    x * swapSum n = swapSum n * x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | single σ r =>
    rw [show single σ r = r • single σ (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one],
      smul_mul_assoc, mul_smul_comm]
    congr 1
    calc single σ (1 : ℂ) * swapSum n
        = single σ (1 : ℂ) * swapSum n * single σ⁻¹ 1 * single σ 1 := by
          rw [mul_assoc _ (single σ⁻¹ 1), single_mul_single, inv_mul_cancel, mul_one,
            ← MonoidAlgebra.one_def, mul_one]
      _ = swapSum n * single σ 1 := by rw [single_mul_swapSum_mul_single]

theorem transpositionSum_eq : transpositionSum n = (1 / 2 : ℂ) • (swapSum n - (n : ℂ) • 1) := by
  rw [swapSum_eq, add_sub_cancel_right, smul_smul]
  norm_num

/-- The transposition class sum is central. -/
theorem transpositionSum_mul_comm (x : MonoidAlgebra ℂ (Perm (Fin n))) :
    x * transpositionSum n = transpositionSum n * x := by
  rw [transpositionSum_eq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, swapSum_mul_comm,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-! ### The coefficient of a transposition in a Young symmetrizer -/

namespace YoungTab

variable {α : Type*} [Fintype α] [DecidableEq α] {μ : YoungDiagram} (cell : α ≃ μ.cells)

theorem swap_mem_rowStab_iff {a b : α} :
    swap a b ∈ rowStab cell ↔ rowOf cell a = rowOf cell b := by
  refine ⟨fun h => ?_, swap_mem_rowStab cell⟩
  have := (mem_rowStab cell).1 h a
  rw [swap_apply_left] at this
  exact this.symm

theorem swap_mem_colStab_iff {a b : α} :
    swap a b ∈ colStab cell ↔ colOf cell a = colOf cell b := by
  refine ⟨fun h => ?_, swap_mem_colStab cell⟩
  have := (mem_colStab cell).1 h a
  rw [swap_apply_left] at this
  exact this.symm

/-- If a transposition `(a b)` factors as a column permutation times a row permutation `q * r`,
then `r = 1` or `r = (a b)`. -/
theorem eq_one_or_eq_swap_of_mul_eq_swap {a b : α} (hab : a ≠ b) {q r : Perm α}
    (hq : q ∈ colStab cell) (hr : r ∈ rowStab cell) (h : q * r = swap a b) :
    r = 1 ∨ r = swap a b := by
  have hfix : ∀ x, x ≠ a → x ≠ b → r x = x := by
    intro x hxa hxb
    have h1 : q (r x) = x := by
      have := congrArg (fun g : Perm α => g x) h
      simpa [swap_apply_of_ne_of_ne hxa hxb] using this
    refine eq_of_rowOf_colOf cell ((mem_rowStab cell).1 hr x) ?_
    have := (mem_colStab cell).1 hq (r x)
    rw [h1] at this
    exact this.symm
  have hmem : ∀ y, y = a ∨ y = b → r y = a ∨ r y = b := by
    intro y hy
    by_contra hc
    push Not at hc
    have h1 : r y = y := r.injective (hfix (r y) hc.1 hc.2)
    rcases hy with rfl | rfl
    · exact hc.1 h1
    · exact hc.2 h1
  rcases hmem a (Or.inl rfl) with ha | ha
  · have hb : r b = b := by
      rcases hmem b (Or.inr rfl) with hb | hb
      · exact absurd (r.injective (hb.trans ha.symm)) (Ne.symm hab)
      · exact hb
    left
    ext x
    by_cases hxa : x = a
    · subst hxa
      simp [ha]
    by_cases hxb : x = b
    · subst hxb
      simp [hb]
    simp [hfix x hxa hxb]
  · have hb : r b = a := by
      rcases hmem b (Or.inr rfl) with hb | hb
      · exact hb
      · exact absurd (r.injective (hb.trans ha.symm)) (Ne.symm hab)
    right
    ext x
    by_cases hxa : x = a
    · subst hxa
      simp [ha]
    by_cases hxb : x = b
    · subst hxb
      simp [hb]
    simp [hfix x hxa hxb, swap_apply_of_ne_of_ne hxa hxb]

/-- The coefficient of a transposition `(a b)` in the Young symmetrizer is `1` if `a, b` share a
row, `-1` if they share a column, and `0` otherwise. -/
theorem coeff_ysym_swap {a b : α} (hab : a ≠ b) :
    (ysym cell).coeff (swap a b) =
      (if rowOf cell a = rowOf cell b then 1 else 0) -
        (if colOf cell a = colOf cell b then 1 else 0) := by
  rw [coeff_ysym, Finset.sum_comm]
  have hinner : ∀ r : Perm α, (∑ q ∈ colStab cell,
      if q * r = swap a b then ((Perm.sign q : ℤ) : ℂ) else 0) =
      if swap a b * r⁻¹ ∈ colStab cell then ((Perm.sign (swap a b * r⁻¹) : ℤ) : ℂ) else 0 := by
    intro r
    simp_rw [← eq_mul_inv_iff_mul_eq]
    exact Finset.sum_ite_eq' _ _ _
  simp_rw [hinner]
  rw [← Fintype.sum_ite_mem]
  have hne : (1 : Perm α) ≠ swap a b := by
    intro h
    have := congrArg (fun g : Perm α => g a) h
    simp only [Perm.coe_one, id_eq, swap_apply_left] at this
    exact hab this
  rw [Fintype.sum_eq_add 1 (swap a b) hne]
  · have h1 : (1 : Perm α) ∈ rowStab cell := one_mem_rowStab cell
    simp only [h1, ite_true, inv_one, mul_one, mul_inv_cancel, one_mem_colStab, Perm.sign_one,
      Perm.sign_swap hab, swap_mem_rowStab_iff, swap_mem_colStab_iff]
    split_ifs <;> simp
  · intro c ⟨hc1, hc2⟩
    by_cases hcr : c ∈ rowStab cell
    · by_cases hcq : swap a b * c⁻¹ ∈ colStab cell
      · exfalso
        rcases eq_one_or_eq_swap_of_mul_eq_swap cell hab hcq hcr (inv_mul_cancel_right _ _) with
          h | h
        · exact hc1 h
        · exact hc2 h
      · simp [hcr, hcq]
    · simp [hcr]

omit [DecidableEq α] in
/-- Counting the cells to the left of a cell in its row. -/
theorem card_filter_rowOf_eq_colOf_lt (b : α) :
    (Finset.univ.filter fun a => rowOf cell a = rowOf cell b ∧ colOf cell a < colOf cell b).card =
      colOf cell b := by
  have h := card_filter_cell cell (fun x : ℕ × ℕ => x.1 = rowOf cell b ∧ x.2 < colOf cell b)
  refine h.trans ?_
  have hb : (rowOf cell b, colOf cell b) ∈ μ := (cell b).2
  have heq : μ.cells.filter (fun x : ℕ × ℕ => x.1 = rowOf cell b ∧ x.2 < colOf cell b) =
      (Finset.range (colOf cell b)).map
        ⟨fun k => (rowOf cell b, k), fun _ _ h => (Prod.ext_iff.1 h).2⟩ := by
    ext ⟨i, k⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_map, Finset.mem_range,
]
    constructor
    · rintro ⟨_, rfl, hk⟩
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k', hk', hkk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkk
      exact ⟨μ.up_left_mem le_rfl hk'.le hb, rfl, hk'⟩
  rw [heq, Finset.card_map, Finset.card_range]

omit [DecidableEq α] in
/-- Counting the cells above a cell in its column. -/
theorem card_filter_colOf_eq_rowOf_lt (b : α) :
    (Finset.univ.filter fun a => colOf cell a = colOf cell b ∧ rowOf cell a < rowOf cell b).card =
      rowOf cell b := by
  have h := card_filter_cell cell (fun x : ℕ × ℕ => x.2 = colOf cell b ∧ x.1 < rowOf cell b)
  refine h.trans ?_
  have hb : (rowOf cell b, colOf cell b) ∈ μ := (cell b).2
  have heq : μ.cells.filter (fun x : ℕ × ℕ => x.2 = colOf cell b ∧ x.1 < rowOf cell b) =
      (Finset.range (rowOf cell b)).map
        ⟨fun k => (k, colOf cell b), fun _ _ h => (Prod.ext_iff.1 h).1⟩ := by
    ext ⟨i, k⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_map, Finset.mem_range,
]
    constructor
    · rintro ⟨_, rfl, hk⟩
      exact ⟨i, hk, rfl⟩
    · rintro ⟨k', hk', hkk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkk
      exact ⟨μ.up_left_mem hk'.le le_rfl hb, rfl, hk'⟩
  rw [heq, Finset.card_map, Finset.card_range]

end YoungTab

/-- Double counting: if `(R, C)` is injective and exactly `C b` elements share `R b` with a smaller
`C`-value, then the number of ordered pairs with equal `R` is `card + 2 ∑ C`. -/
theorem sum_sum_ite_eq_of_count {α : Type*} [Fintype α] [DecidableEq α] (R C : α → ℕ)
    (hinj : ∀ a b, R a = R b → C a = C b → a = b)
    (hcount : ∀ b, (Finset.univ.filter fun a => R a = R b ∧ C a < C b).card = C b) :
    ∑ a, ∑ b, (if R a = R b then (1 : ℂ) else 0) = Fintype.card α + 2 * ∑ b, (C b : ℂ) := by
  have hpt : ∀ a b, (if R a = R b then (1 : ℂ) else 0) = (if a = b then 1 else 0) +
      (if R a = R b ∧ C a < C b then 1 else 0) + (if R b = R a ∧ C b < C a then 1 else 0) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp
    by_cases hR : R a = R b
    · have hC : C a ≠ C b := fun hC => hab (hinj a b hR hC)
      rcases lt_or_gt_of_ne hC with h | h
      · simp [hab, hR, h, not_lt.2 h.le]
      · simp [hab, hR, h, not_lt.2 h.le]
    · simp [hab, hR, Ne.symm hR]
  have hc : ∀ b, ∑ a, (if R a = R b ∧ C a < C b then (1 : ℂ) else 0) = C b := by
    intro b
    rw [Finset.sum_boole, hcount]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if R a = R b ∧ C a < C b then (1 : ℂ) else 0)]
  simp only [hc, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  ring

/-! ### The content eigenvalue of the transposition class sum -/

/-- The content sum `∑_{x ∈ λ} c(x)` of a partition, where the content of the cell in row `i` and
column `j` is `c(i, j) = j - i`. -/
@[expose] def contentSum {n : ℕ} (p : Nat.Partition n) : ℤ :=
  ∑ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℤ) - x.1)

theorem sum_sum_coeff_youngSymmetrizer_swap (p : Nat.Partition n) :
    ∑ a : Fin n, ∑ b : Fin n, (youngSymmetrizer p).coeff (swap a b) =
      (n : ℂ) + 2 * (contentSum p : ℂ) := by
  set cell := tabCell p
  have hpt : ∀ a b : Fin n, (youngSymmetrizer p).coeff (swap a b) = (if a = b then 1 else 0) +
      (if YoungTab.rowOf cell a = YoungTab.rowOf cell b then 1 else 0) -
        (if YoungTab.colOf cell a = YoungTab.colOf cell b then 1 else 0) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [swap_self, youngSymmetrizer_eq_ysym, show Equiv.refl (Fin n) = 1 from rfl,
        YoungTab.coeff_one_ysym]
      simp
    · rw [youngSymmetrizer_eq_ysym, YoungTab.coeff_ysym_swap cell hab]
      simp [hab]
  have hR := sum_sum_ite_eq_of_count (YoungTab.rowOf cell) (YoungTab.colOf cell)
    (fun a b hr hc => YoungTab.eq_of_rowOf_colOf cell hr hc)
    (YoungTab.card_filter_rowOf_eq_colOf_lt cell)
  have hC := sum_sum_ite_eq_of_count (YoungTab.colOf cell) (YoungTab.rowOf cell)
    (fun a b hc hr => YoungTab.eq_of_rowOf_colOf cell hr hc)
    (YoungTab.card_filter_colOf_eq_rowOf_lt cell)
  have hcontent : ∑ b : Fin n, ((YoungTab.colOf cell b : ℂ) - YoungTab.rowOf cell b) =
      (contentSum p : ℂ) := by
    rw [contentSum, Int.cast_sum, ← Finset.sum_coe_sort (YoungDiagram.ofPartition p).cells,
      ← Equiv.sum_comp cell]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hpt a b]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hR, hC, Fintype.card_fin, ← hcontent, Finset.sum_sub_distrib]
  ring

theorem sum_sum_spechtChar_swap (p : Nat.Partition n) :
    ∑ a : Fin n, ∑ b : Fin n, spechtChar p (swap a b) =
      spechtChar p 1 * ((n : ℂ) + 2 * (contentSum p : ℂ)) := by
  have hκ : youngKappa p * ∑ a : Fin n, ∑ b : Fin n, spechtChar p (swap a b) =
      (n.factorial : ℂ) * ((n : ℂ) + 2 * (contentSum p : ℂ)) := by
    simp_rw [Finset.mul_sum, youngKappa_mul_spechtChar, swap_inv]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    have hμ : ∀ μ : Perm (Fin n), ∑ a : Fin n, ∑ b : Fin n,
        (youngSymmetrizer p).coeff (μ⁻¹ * swap a b * μ) = (n : ℂ) + 2 * (contentSum p : ℂ) := by
      intro μ
      rw [← sum_sum_coeff_youngSymmetrizer_swap p]
      refine Fintype.sum_equiv μ⁻¹ _ _ fun a => Fintype.sum_equiv μ⁻¹ _ _ fun b => ?_
      rw [swap_apply_apply, inv_inv]
    simp_rw [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hf := spechtChar_one_ne_zero' p
  rw [youngKappa_eq] at hκ
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp at hκ
  linear_combination hκ

theorem trace_spechtAct_swapSum (p : Nat.Partition n) :
    LinearMap.trace ℂ (spechtSpace p) (spechtAct p (swapSum n)) =
      ∑ a : Fin n, ∑ b : Fin n, spechtChar p (swap a b) := by
  rw [trace_spechtAct, swapSum]
  simp_rw [coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- `∑_{a, b} (a b)` acts on the Specht module `V^p` by `n + 2 ∑_{x ∈ p} c(x)`. -/
theorem swapSum_mul_of_mem_spechtSpace (p : Nat.Partition n)
    {v : MonoidAlgebra ℂ (Perm (Fin n))} (hv : v ∈ spechtSpace p) :
    swapSum n * v = ((n : ℂ) + 2 * (contentSum p : ℂ)) • v := by
  obtain ⟨s, hs⟩ := exists_smul_of_central p (swapSum n) swapSum_mul_comm
  have htr := trace_spechtAct_swapSum p
  rw [hs, map_smul, LinearMap.trace_id, ← spechtChar_one_eq_finrank', sum_sum_spechtChar_swap,
    smul_eq_mul, mul_comm] at htr
  have hsv : s = (n : ℂ) + 2 * (contentSum p : ℂ) :=
    mul_left_cancel₀ (spechtChar_one_ne_zero' p) htr
  have h := congrArg Subtype.val (LinearMap.congr_fun hs ⟨v, hv⟩)
  rw [spechtAct_apply_coe] at h
  rw [h, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul, hsv]

/-- **Content eigenvalue** (Frobenius–Jucys): the class sum of transpositions acts on the Specht
module `V^p` by the content sum `∑_{x ∈ p} c(x)`. -/
theorem transpositionSum_mul_of_mem_spechtSpace (p : Nat.Partition n)
    {v : MonoidAlgebra ℂ (Perm (Fin n))} (hv : v ∈ spechtSpace p) :
    transpositionSum n * v = (contentSum p : ℂ) • v := by
  rw [transpositionSum_eq, smul_mul_assoc, sub_mul, swapSum_mul_of_mem_spechtSpace p hv,
    smul_mul_assoc, one_mul, ← sub_smul, smul_smul]
  congr 1
  ring

/-- The transposition class sum times the central idempotent: `T e_p = (∑_{x ∈ p} c(x)) e_p`. -/
theorem transpositionSum_mul_centralIdempotent (p : Nat.Partition n) :
    transpositionSum n * centralIdempotent p = (contentSum p : ℂ) • centralIdempotent p := by
  rw [← sub_eq_zero]
  refine eq_zero_of_mul_spechtSpace_eq_zero _ fun q v hv => ?_
  rw [sub_mul, mul_assoc, smul_mul_assoc]
  have h1 := centralIdempotent_mul_apply p q ⟨v, hv⟩
  simp only at h1
  rw [h1, mul_smul_comm]
  by_cases hpq : p = q
  · subst hpq
    rw [transpositionSum_mul_of_mem_spechtSpace p hv]
    simp
  · simp [hpq]

/-! ### Jucys–Murphy eigenvalues on Gelfand–Tsetlin vectors -/

/-- The partial transposition sum `∑_{i < j < m} (i j) = ∑_{j < m} J_j` in `ℂ[S_n]`. -/
@[expose] noncomputable def partialTranspositionSum (n m : ℕ) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), jucysMurphy n j

theorem blockEquiv_inl_eq_castLE {m : ℕ} (hm : m ≤ n) (i : Fin m) :
    blockEquiv hm (Sum.inl i) = Fin.castLE hm i := by
  ext
  simp [blockEquiv]

/-- The standard embedding `ℂ[S_m] → ℂ[S_n]` sends `∑_{i < j < m} (i j)` to the partial transposition
sum. -/
theorem blockLeftAlg_transpositionSum {m : ℕ} (hm : m ≤ n) :
    blockLeftAlg hm (transpositionSum m) = partialTranspositionSum n m := by
  rw [transpositionSum, map_sum, partialTranspositionSum]
  symm
  refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.1 hj).2⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_univ _
  · intro j₁ hj₁ j₂ hj₂ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j _
    exact ⟨Fin.castLE hm j, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
  · intro j hj
    rw [jucysMurphy, jucysMurphy, map_sum]
    have hjm : j.val < m := (Finset.mem_filter.1 hj).2
    refine Finset.sum_bij (fun i hi => (⟨i.val, lt_trans (Finset.mem_filter.1 hi).2 hjm⟩ : Fin m))
      ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      refine ⟨Fin.castLE hm i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      exact (Finset.mem_filter.1 hi).2
    · intro i _
      rw [blockLeftAlg_single, blockPerm_swap_one, blockEquiv_inl_eq_castLE, blockEquiv_inl_eq_castLE]
      rfl

theorem jucysMurphy_eq_sub (j : Fin n) :
    jucysMurphy n j = partialTranspositionSum n (j.val + 1) - partialTranspositionSum n j.val := by
  rw [eq_sub_iff_add_eq, partialTranspositionSum, partialTranspositionSum]
  have h : Finset.univ.filter (fun k : Fin n => k.val < j.val + 1) =
      insert j (Finset.univ.filter fun k : Fin n => k.val < j.val) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert (by simp), add_comm]

/-- If `v` lies in the `δ`-isotypic part for `S_k ⊆ S_n`, then `∑_{i < j < k} (i j)` acts on `v` by
the content sum of `δ`. -/
theorem partialTranspositionSum_mul_eq_smul {k : ℕ} (hk : k ≤ n) (δ : Nat.Partition k)
    {v : MonoidAlgebra ℂ (Perm (Fin n))}
    (hδ : blockLeftAlg hk (centralIdempotent δ) * v = v) :
    partialTranspositionSum n k * v = (contentSum δ : ℂ) • v := by
  rw [← blockLeftAlg_transpositionSum hk, ← hδ, ← mul_assoc, ← map_mul,
    transpositionSum_mul_centralIdempotent, map_smul, smul_mul_assoc]

/-- **Jucys–Murphy content eigenvalue.** If `v ∈ ℂ[S_n]` lies in the `β`-isotypic part for
`S_m` and in the `γ`-isotypic part for `S_{m+1}`, then `J_m v = (c(γ) - c(β)) v`, where `c` is the
content sum. When `γ` is `β` plus one cell `x`, this is the content `c(x)`
(`contentSum_sub_contentSum_of_cells_eq_insert`). -/
theorem jucysMurphy_mul_eq_smul {m : ℕ} (hm : m < n) (β : Nat.Partition m)
    (γ : Nat.Partition (m + 1)) {v : MonoidAlgebra ℂ (Perm (Fin n))}
    (hβ : blockLeftAlg hm.le (centralIdempotent β) * v = v)
    (hγ : blockLeftAlg (Nat.succ_le_of_lt hm) (centralIdempotent γ) * v = v) :
    jucysMurphy n ⟨m, hm⟩ * v = ((contentSum γ : ℂ) - contentSum β) • v := by
  rw [jucysMurphy_eq_sub, sub_mul, partialTranspositionSum_mul_eq_smul _ γ hγ,
    partialTranspositionSum_mul_eq_smul _ β hβ, sub_smul]

/-- Adding one cell `x` to a diagram raises its content sum by the content `c(x)`. -/
theorem contentSum_sub_contentSum_of_cells_eq_insert {m : ℕ} (β : Nat.Partition m)
    (γ : Nat.Partition (m + 1)) {x : ℕ × ℕ} (hx : x ∉ (YoungDiagram.ofPartition β).cells)
    (h : (YoungDiagram.ofPartition γ).cells = insert x (YoungDiagram.ofPartition β).cells) :
    contentSum γ - contentSum β = (x.2 : ℤ) - x.1 := by
  rw [contentSum, contentSum, h, Finset.sum_insert hx, add_sub_cancel_right]

/-- A product of elements each acting on `v` by a scalar acts on `v` by the product of the scalars. -/
theorem ofFn_prod_mul_eq_smul {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} (f : Fin p → A)
    (s : Fin p → ℂ) {v : A} (h : ∀ i, f i * v = s i • v) :
    (List.ofFn f).prod * v = (∏ i, s i) • v := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, ih (fun i => f i.succ) (fun i => s i.succ)
      (fun i => h i.succ), mul_smul_comm, h 0, smul_smul, Fin.prod_univ_succ, mul_comm]

/-- **Shifted Jucys–Murphy product on a Gelfand–Tsetlin vector.** Let `v ∈ ℂ[S_{t+p}]` lie, for each
`t ≤ m ≤ t + p`, in the `β m`-isotypic part for `S_m`. Then
`∏_{j=t}^{t+p-1} (z + J_j) v = ∏_{i < p} (z + c(β_{t+i+1}) - c(β_{t+i})) v`. -/
theorem prod_jucysMurphy_mul_eq_smul (t p : ℕ) (β : (m : ℕ) → Nat.Partition m) (z : ℂ)
    {v : MonoidAlgebra ℂ (Perm (Fin (t + p)))}
    (hv : ∀ (m : ℕ) (hm : m ≤ t + p), t ≤ m →
      blockLeftAlg hm (centralIdempotent (β m)) * v = v) :
    (List.ofFn fun i : Fin p =>
        algebraMap ℂ (MonoidAlgebra ℂ (Perm (Fin (t + p)))) z +
          jucysMurphy (t + p) (Fin.natAdd t i)).prod * v =
      (∏ i : Fin p, (z + ((contentSum (β (t + i + 1)) : ℂ) - contentSum (β (t + i))))) • v := by
  refine ofFn_prod_mul_eq_smul _ _ fun i => ?_
  have hlt : t + i.val < t + p := Nat.add_lt_add_left i.2 t
  have hJ := jucysMurphy_mul_eq_smul hlt (β (t + i)) (β (t + i + 1))
    (hv _ hlt.le (Nat.le_add_right t i)) (hv _ hlt (by omega))
  rw [add_mul, ← Algebra.smul_def, show Fin.natAdd t i = ⟨t + i.val, hlt⟩ from rfl, hJ, ← add_smul]

/-- For a chain of diagrams adding one cell `x i` at each step, the shifted content factors
telescope to `∏_{x ∈ ν/β} (z + c(x))` over the skew diagram `ν/β = β_{t+p} / β_t`. -/
theorem prod_content_sub_eq_prod_sdiff (t p : ℕ) (β : (m : ℕ) → Nat.Partition m) (z : ℂ)
    (x : ℕ → ℕ × ℕ)
    (hx : ∀ i < p, x i ∉ (YoungDiagram.ofPartition (β (t + i))).cells ∧
      (YoungDiagram.ofPartition (β (t + i + 1))).cells =
        insert (x i) (YoungDiagram.ofPartition (β (t + i))).cells) :
    ∏ i : Fin p, (z + ((contentSum (β (t + i + 1)) : ℂ) - contentSum (β (t + i)))) =
      ∏ y ∈ (YoungDiagram.ofPartition (β (t + p))).cells \ (YoungDiagram.ofPartition (β t)).cells,
        (z + ((y.2 : ℂ) - y.1)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hx' : ∀ i < p, x i ∉ (YoungDiagram.ofPartition (β (t + i))).cells ∧
        (YoungDiagram.ofPartition (β (t + i + 1))).cells =
          insert (x i) (YoungDiagram.ofPartition (β (t + i))).cells :=
      fun i hi => hx i (Nat.lt_succ_of_lt hi)
    have hsub : ∀ k ≤ p, (YoungDiagram.ofPartition (β t)).cells ⊆
        (YoungDiagram.ofPartition (β (t + k))).cells := by
      intro k hk
      induction k with
      | zero => exact subset_rfl
      | succ k ihk =>
        rw [← add_assoc, (hx k (by omega)).2]
        exact (ihk (by omega)).trans (Finset.subset_insert _ _)
    obtain ⟨hxp, hcell⟩ := hx p (Nat.lt_succ_self p)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih hx', ← add_assoc, hcell, Finset.insert_sdiff_of_notMem _
      (fun h => hxp (hsub p le_rfl h)), Finset.prod_insert (fun h => hxp (Finset.mem_sdiff.1 h).1),
      mul_comm]
    congr 1
    have := contentSum_sub_contentSum_of_cells_eq_insert (β (t + p)) (β (t + p + 1)) hxp hcell
    rw [← Int.cast_sub, this]
    push_cast
    ring

/-! ### Column positivity -/

section ColumnPositivity

open scoped ComplexOrder

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- **Column positivity as a sum of squares**. For a product tensor `u ⊗ w` with
`u = (u_{I,J})` on the long block and `w = (w_{K,L})` on the short block, the overlap
`⟨u ⊗ w, τ (u ⊗ w)⟩` with the partial swap `τ` exchanging the positions `J` and `K` equals
`∑_{I,L} |∑_J \bar u_{I,J} w_{J,L}|²`. -/
theorem sum_star_mul_partialSwap_eq_sum_norm_sq (u : α → β → ℂ) (w : β → γ → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, star (u i j * w k l) * (u i k * w j l) =
      ∑ i, ∑ l, ((‖∑ j, star (u i j) * w j l‖ ^ 2 : ℝ) : ℂ) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm,
    Finset.sum_congr rfl fun l _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', star_mul', star_star]
  ring

/-- **Column positivity**: the partial-swap overlap of a product tensor is a
nonnegative real number. -/
theorem sum_star_mul_partialSwap_nonneg (u : α → β → ℂ) (w : β → γ → ℂ) :
    0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, star (u i j * w k l) * (u i k * w j l) := by
  rw [sum_star_mul_partialSwap_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
    Complex.zero_le_real.2 (sq_nonneg _)

end ColumnPositivity

/-! ### The elementary identities and the `C_* = 20` estimate in `paper/paper.tex` -/

section RectangleTest

/-- The expansion step in `paper/paper.tex`: `(y + c) (y+1)^{\overline l} = (y+1)^{\overline{l+1}} +
(c - l - 1) (y+1)^{\overline l}`. -/
theorem mul_risingProd_eq (y c : ℝ) (l : ℕ) :
    (y + c) * ∏ i ∈ Finset.range l, (y + 1 + i) =
      ∏ i ∈ Finset.range (l + 1), (y + 1 + i) + (c - l - 1) * ∏ i ∈ Finset.range l, (y + 1 + i) := by
  rw [Finset.prod_range_succ]
  ring

/-- The rectangle-test polynomials `F_{d,l}(y) = (-1)^d y^{\underline d} (y+1)^{\overline l}`. -/
@[expose] noncomputable def rectF (d l : ℕ) (y : ℝ) : ℝ :=
  (-1) ^ d * (∏ i ∈ Finset.range d, (y - i)) * ∏ i ∈ Finset.range l, (y + 1 + i)

/-- The degree-raising identity in `paper/paper.tex`: `(d + l + 1) F_{d,l} = F_{d+1,l} + F_{d,l+1}`. -/
theorem rectF_degree_raise (d l : ℕ) (y : ℝ) :
    ((d : ℝ) + l + 1) * rectF d l y = rectF (d + 1) l y + rectF d (l + 1) y := by
  simp only [rectF, Finset.prod_range_succ, pow_succ]
  ring

/-- The reciprocal falling factorial step in `paper/paper.tex`:
`(u - ρ) / u^{\underline s} = 1 / u^{\underline{s-1}} + (s - 1 - ρ) / u^{\underline s}`, whenever
`u` is not one of the poles `0, …, s - 1`. -/
theorem sub_mul_inv_fallingProd (u ρ : ℝ) (s : ℕ)
    (hu : ∀ i ∈ Finset.range (s + 1), u - i ≠ 0) :
    (u - ρ) * (∏ i ∈ Finset.range (s + 1), (u - i))⁻¹ =
      (∏ i ∈ Finset.range s, (u - i))⁻¹ +
        ((s : ℝ) - ρ) * (∏ i ∈ Finset.range (s + 1), (u - i))⁻¹ := by
  have hP : ∏ i ∈ Finset.range s, (u - i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi =>
      hu i (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hi)))
  have hs : u - s ≠ 0 := hu s (Finset.mem_range.2 (Nat.lt_succ_self s))
  rw [Finset.prod_range_succ]
  field_simp
  ring

/-- **The `C_* = 20` estimate in `paper/paper.tex`**: for every `C ≥ 20`,
`4 e (2C + 1) (4 / (C - 6))^5 < 1`. -/
theorem widthDrop_bracket_lt_one {C : ℝ} (hC : 20 ≤ C) :
    4 * Real.exp 1 * (2 * C + 1) * (4 / (C - 6)) ^ 5 < 1 := by
  have hx : 14 ≤ C - 6 := by linarith
  have hx0 : 0 < C - 6 := by linarith
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have h4 : (14 : ℝ) ^ 4 ≤ (C - 6) ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have h5 : (14 : ℝ) ^ 4 * (C - 6) ≤ (C - 6) ^ 5 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h4 hx0.le
  have hlin : 4 * Real.exp 1 * (2 * C + 1) * 4 ^ 5 < (14 : ℝ) ^ 4 * (C - 6) := by
    have h2C : 0 < 2 * C + 1 := by linarith
    have : 4 * Real.exp 1 * (2 * C + 1) * 4 ^ 5 < 4 * 2.7182818286 * (2 * C + 1) * 4 ^ 5 := by
      have := mul_lt_mul_of_pos_right he h2C
      nlinarith
    nlinarith
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
  linarith

/-- The `r`-th power of the `C_* = 20` bracket is below `1` for every `r ≥ 1`. -/
theorem widthDrop_bracket_pow_lt_one {C : ℝ} (hC : 20 ≤ C) {r : ℕ} (hr : r ≠ 0) :
    (4 * Real.exp 1 * (2 * C + 1) * (4 / (C - 6)) ^ 5) ^ r < 1 := by
  have hx0 : 0 < C - 6 := by linarith
  have h2C : 0 < 2 * C + 1 := by linarith
  exact pow_lt_one₀ (by positivity) (widthDrop_bracket_lt_one hC) hr

end RectangleTest

end Lieb
