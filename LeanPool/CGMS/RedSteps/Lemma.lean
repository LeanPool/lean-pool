/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.RedSteps.Basic
import LeanPool.CGMS.Ramsey.Bounds
import LeanPool.CGMS.RedSteps.Neighbourhoods
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

/-!
# Red steps: Lemmas 5.1 to 5.4

This file proves the main results of Section 5 of the paper on red steps and density-boost steps
of the book algorithm. Lemma 5.1 (`redDensity_dichotomy`) gives a lower bound for the red density
of the
neighbourhoods of the central vertex at a red or density-boost step. Lemma 5.2
(`pseq_succ_sub_ge_of_dboostStep`) deduces
a lower bound for the increase `pseq (i+1) - pseq i` of the red density at a density-boost step,
and Lemma 5.3 (`pseq_le_succ_and_beta_ge_of_dboostStep`) shows that the density does not decrease
at such a step and that
`β ≥ 1/k^2`. Lemma 5.4 (`weight_centralVx_ge`) is the lower bound `weight X Y x ≥ -|X| / k^5` for
the central
vertex `x`; its proof uses Observation 5.5 (`sum_Weight_ge0`) and the Ramsey-number estimate
`ramseyNumber_ceil_rpow_ge_pow_mul`.

The proof of Lemma 5.1 combines the pieces proved in `CGMS.RedSteps.Neighbourhoods` with two further
facts proved here, `red51_Y_NRY` and `red51_fact15`.

This file translates part of the Isabelle theory `Red_Steps.thy` (lines 55–909) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.sum_Weight_ge0`: Observation 5.5, `∑ x, ∑ x', edgeWeight X Y x x' ≥ 0`.
* `CGMS.Book.weight_centralVx_ge`: **Lemma 5.4**, the lower bound on the weight of the central
  vertex.
* `CGMS.Book.redDensity_dichotomy`: **Lemma 5.1**, the density of the neighbourhoods of the central
  vertex.
* `CGMS.Book.pseq_succ_sub_ge_of_dboostStep`: **Lemma 5.2**, the density increase at a
  density-boost step.
* `CGMS.Book.pseq_le_succ_and_beta_ge_of_dboostStep`: **Lemma 5.3**, the density does not decrease
  at a density-boost step.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/
public section

/-!
### `Red_5_1`'s `Y_NRY` fact, and fact `15`

Lean counterpart of two further pieces of Isabelle's `Red_5_1`
(`Red_Steps.thy` lines 636–663) needed to feed `red51_NBX_nonempty`/`red51_fact_B_chain`:
`Y_NRY` (`|Y|/(2k) ≤ |NRY|`, from `Red_5_8` applied at
`i-1`) and fact `15` itself (the `False`-branch's lower bound on `∑ y ∈
NBX, edgeWeight X Y x y`, from the `False` case hypothesis plus the
`weight = ∑NRX + ∑NBX` split).
-/

section Red51YNRY

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

private lemma eps_le_quarter {k : ℕ} (hk : 256 ≤ k) : eps k ≤ 1 / 4 := by
  have h := Real.rpow_le_rpow (by norm_num) (show (256 : ℝ) ≤ k by exact_mod_cast hk)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)] at h
  rw [eps, show -(1 : ℝ) / 4 = -(1 / 4) by ring, Real.rpow_neg (by positivity), ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h; exact h)

/-- **`Y_NRY`**: `|Y|/(2k) ≤ |NRY|`. Lean counterpart of Isabelle's
`Red_Steps.thy` lines 657–663: applies `Red_5_8` at `i-1` (the
degree-regularisation step before `i`), combined with `pseq (i-1) >
1/k` and `ε ≤ 1/4` (from `k ≥ 256`). -/
theorem red51_Y_NRY {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep})
    (hk256 : 256 ≤ B.k) (hxX : B.cvx i ∈ B.xSeq i) :
    (B.ySeq i).card / (2 * (B.k : ℝ)) ≤ ((B.ySeq i).filter (B.Red.Adj (B.cvx i))).card := by
  have hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := by
    rcases B.mem_stepClass_iff.mp hi with h | h
    exacts [B.mem_stepClass_iff.mpr (Or.inl h), B.mem_stepClass_iff.mpr (Or.inr (Or.inr h))]
  have hodd := B.step_odd hiRBS
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact hodd (by decide))
  have hred58 := B.card_redNeighbour_ge_of_degreeReg (B.dreg_before_step hiRBS) hxX
  have hnothalted : j + 1 ∉ B.StepClass {StepKind.halted} := fun h => by
    have h1 := B.mem_stepClass_iff.mp hi
    rw [(B.mem_stepClass_singleton_iff .halted _).mp h] at h1
    exact absurd h1 (by decide)
  have pm1 : 1 / (B.k : ℝ) < B.pseq j :=
    B.not_halted_pee_gt (B.stepClass_not_halted hnothalted (Nat.le_succ j))
  have hA : (1 : ℝ) / 2 ≤ 1 - eps B.k ^ ((1 : ℝ) / 2) := by
    have h := Real.rpow_le_rpow (eps_nonneg B.k) (eps_le_quarter hk256)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    linarith
  have hle : (1 : ℝ) / (2 * B.k) ≤ (1 - eps B.k ^ ((1 : ℝ) / 2)) * B.pseq j :=
    calc (1 : ℝ) / (2 * B.k) = 1 / 2 * (1 / B.k) := by ring
      _ ≤ _ := mul_le_mul hA pm1.le (by positivity) (by linarith)
  calc ((B.ySeq (j + 1)).card : ℝ) / (2 * B.k)
      = (B.ySeq (j + 1)).card * (1 / (2 * B.k)) := by ring
    _ ≤ (B.ySeq (j + 1)).card * ((1 - eps B.k ^ ((1 : ℝ) / 2)) * B.pseq j) := by gcongr
    _ = (1 - eps B.k ^ ((1 : ℝ) / 2)) * B.pseq j * (B.ySeq (j + 1)).card := by ring
    _ ≤ _ := hred58

/-- **Fact `15`**: the `False`-branch's lower bound on `∑ y ∈ NBX,
edgeWeight X Y x y`. Lean counterpart of Isabelle's `Red_Steps.thy` lines
636–641: from the `False` case (of `Red_5_1`'s own case split) plus
`weight X Y x = ∑NRX edgeWeight + ∑NBX edgeWeight`. -/
theorem red51_fact15 {X Y : Finset B.V} {x : B.V}
    (hFalse : ¬ ((∑ y ∈ X.filter (B.Red.Adj x), B.edgeWeight X Y x y) ≥
      -(B.alpha (B.hgt (genDensity B.Red X Y))) *
        (X.filter (B.Red.Adj x)).card * (Y.filter (B.Red.Adj x)).card / Y.card)) :
    (∑ y ∈ X.filter (B.Blue.Adj x), B.edgeWeight X Y x y) ≥
      B.weight X Y x + B.alpha (B.hgt (genDensity B.Red X Y)) *
        (X.filter (B.Red.Adj x)).card * (Y.filter (B.Red.Adj x)).card / Y.card := by
  have hweight : B.weight X Y x =
      (∑ y ∈ X.filter (B.Red.Adj x), B.edgeWeight X Y x y) +
        ∑ y ∈ X.filter (B.Blue.Adj x), B.edgeWeight X Y x y := by
    unfold weight
    rw [← B.filter_red_union_filter_blue (X := X) (x := x)]
    exact Finset.sum_union B.disjoint_filter_red_filter_blue
  have hFalse' : (∑ y ∈ X.filter (B.Red.Adj x), B.edgeWeight X Y x y) +
      B.alpha (B.hgt (genDensity B.Red X Y)) * (X.filter (B.Red.Adj x)).card *
        (Y.filter (B.Red.Adj x)).card / Y.card < 0 := by
    have h := not_le.mp hFalse
    have heq : -B.alpha (B.hgt (genDensity B.Red X Y)) * (X.filter (B.Red.Adj x)).card *
        (Y.filter (B.Red.Adj x)).card / Y.card =
        -(B.alpha (B.hgt (genDensity B.Red X Y)) * (X.filter (B.Red.Adj x)).card *
          (Y.filter (B.Red.Adj x)).card / Y.card) := by ring
    rw [heq] at h
    linarith [h]
  linarith [hweight, hFalse']

end Book

end CGMS

end Red51YNRY

/-!
### `sum_Weight_ge0`

Lean counterpart of Isabelle's `sum_Weight_ge0` (`Red_Steps.thy` lines
55–103 — "Observation 5.5" of the paper): `∑x∈X∑x'∈X, edgeWeight X Y x x' ≥ 0` for disjoint `X`, `Y`
— the opening lemma of `Red_Steps.thy`'s "Density-boost steps" section.
-/

section SumWeightGe0

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **Double-counting**: `∑y∈Y, card(X.filter(Red.Adj y))^2 = ∑x∈X∑x'∈X,
card((Y.filter(Red.Adj x)).filter(Red.Adj x'))`. A building block for
`sum_Weight_ge0`, replacing Isabelle's explicit `bij_betw` (`Red_Steps.
thy` lines 81–98) with a sum-of-indicators reordering. -/
theorem sq_sum_eq_double_sum (X Y : Finset B.V) :
    ∑ y ∈ Y, (X.filter (B.Red.Adj y)).card ^ 2 =
      ∑ x ∈ X, ∑ x' ∈ X, ((Y.filter (B.Red.Adj x)).filter (B.Red.Adj x')).card := by
  have hcy : ∀ y : B.V, (X.filter (B.Red.Adj y)).card =
      ∑ x ∈ X, (if B.Red.Adj x y then 1 else 0) := by
    intro y
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun x _ => by simp only [B.Red.adj_comm]
  have hxx' : ∀ x x' : B.V, ((Y.filter (B.Red.Adj x)).filter (B.Red.Adj x')).card =
      ∑ y ∈ Y, (if B.Red.Adj x y ∧ B.Red.Adj x' y then 1 else 0) := by
    intro x x'
    rw [Finset.filter_filter, Finset.card_filter]
  calc ∑ y ∈ Y, (X.filter (B.Red.Adj y)).card ^ 2
      = ∑ y ∈ Y, (∑ x ∈ X, (if B.Red.Adj x y then 1 else 0)) *
          (∑ x' ∈ X, (if B.Red.Adj x' y then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [sq, hcy y]
    _ = ∑ y ∈ Y, ∑ x ∈ X, ∑ x' ∈ X,
          (if B.Red.Adj x y then 1 else 0) * (if B.Red.Adj x' y then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_mul_sum]
    _ = ∑ y ∈ Y, ∑ x ∈ X, ∑ x' ∈ X, (if B.Red.Adj x y ∧ B.Red.Adj x' y then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro x' _
        by_cases h1 : B.Red.Adj x y <;> by_cases h2 : B.Red.Adj x' y <;>
          simp only [h1, h2, and_self, and_true, and_false, ite_true,
            ite_false, mul_one, mul_zero]
    _ = ∑ x ∈ X, ∑ x' ∈ X, ∑ y ∈ Y, (if B.Red.Adj x y ∧ B.Red.Adj x' y then 1 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x ∈ X, ∑ x' ∈ X, ((Y.filter (B.Red.Adj x)).filter (B.Red.Adj x')).card := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro x' _
        rw [hxx']

/-- **`edge_card Red X Y = red_density X Y * card X * card Y`** (as
reals). A building block for `sum_Weight_ge0`, unfolding `gen_density`'s
division while handling the `card X = 0`/`card Y = 0` junk cases. -/
theorem edgeCard_eq_genDensity_mul (X Y : Finset B.V) :
    ((edgeCard B.Red X Y : ℕ) : ℝ) = genDensity B.Red X Y * (X.card : ℝ) * (Y.card : ℝ) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  have := hX.card_pos
  have := hY.card_pos
  unfold genDensity
  field_simp

/-- **`sum_Weight_ge0`**: `∑x∈X∑x'∈X, edgeWeight X Y x x' ≥ 0` for disjoint
`X`, `Y`. Lean counterpart of Isabelle's `sum_Weight_ge0` (`Red_Steps.
thy` lines 55–103). -/
theorem sum_Weight_ge0 (X Y : Finset B.V) :
    0 ≤ ∑ x ∈ X, ∑ x' ∈ X, B.edgeWeight X Y x x' := by
  rcases eq_or_ne Y.card 0 with hY0 | hY0
  · have hYe : Y = ∅ := Finset.card_eq_zero.mp hY0
    subst hYe
    simp [edgeWeight]
  have hYR : (Y.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hY0
  have hYRpos : (0 : ℝ) < (Y.card : ℝ) := by positivity
  set d := genDensity B.Red X Y with hddef
  set G : ℝ := ∑ x ∈ X, ∑ x' ∈ X, (((Y.filter (B.Red.Adj x)).filter (B.Red.Adj x')).card : ℝ)
    with hGdef
  set F : ℝ := ∑ x ∈ X, ((Y.filter (B.Red.Adj x)).card : ℝ) with hFdef
  have hexpand : ∑ x ∈ X, ∑ x' ∈ X, B.edgeWeight X Y x x' =
      (Y.card : ℝ)⁻¹ * (G - d * ((X.card : ℝ) * F)) := by
    simp only [edgeWeight, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hedge : (edgeCard B.Red X Y : ℝ) = d * (X.card : ℝ) * (Y.card : ℝ) :=
    B.edgeCard_eq_genDensity_mul X Y
  have hFval : F = d * (X.card : ℝ) * (Y.card : ℝ) := by
    rw [← hedge, hFdef]
    unfold edgeCard
    push_cast
    rfl
  have hCS : (∑ y ∈ Y, ((X.filter (B.Red.Adj y)).card : ℝ)) ^ 2 ≤
      (Y.card : ℝ) * ∑ y ∈ Y, ((X.filter (B.Red.Adj y)).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hCS_real : (∑ y ∈ Y, ((X.filter (B.Red.Adj y)).card : ℝ)) = (edgeCard B.Red X Y : ℝ) := by
    exact_mod_cast (edgeCard_eq_sum_neighbours B.Red X Y).symm
  have hdc_real : (∑ y ∈ Y, ((X.filter (B.Red.Adj y)).card : ℝ) ^ 2) = G := by
    rw [hGdef]
    exact_mod_cast B.sq_sum_eq_double_sum X Y
  rw [hCS_real, hedge, hdc_real] at hCS
  have hkey : d ^ 2 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ≤ G :=
    le_of_mul_le_mul_left (by nlinarith [hCS]) hYRpos
  rw [hexpand]
  refine mul_nonneg (by positivity) ?_
  rw [hFval]
  nlinarith [hkey]

end Book

end CGMS

end SumWeightGe0

/-!
### `Red_5_4`: building blocks

Lean counterpart of the local `have`s inside Isabelle's `Red_5_4`
(`Red_Steps.thy` lines 258–371). The following results are the pieces this
substantial proposition needs, piece by piece; piece (2), `w_maximal`, is
`weight_le_weight_cvx` (`CGMS.RedSteps.Basic`).
-/

section Red54

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`weight X Y y + edgeWeight X Y y y = ∑x'∈X edgeWeight X Y y x'`**, for
`y ∈ X`: `weight`'s defining sum over `X∖{y}` plus the missing `y = y`
diagonal term recovers the full sum over `X`. -/
theorem weight_add_diag_eq_sum {X : Finset B.V} {y : B.V} (hy : y ∈ X)
    (Y : Finset B.V) :
    B.weight X Y y + B.edgeWeight X Y y y = ∑ x' ∈ X, B.edgeWeight X Y y x' := by
  change (∑ x' ∈ X \ {y}, B.edgeWeight X Y y x') + B.edgeWeight X Y y y = ∑ x' ∈ X, B.edgeWeight X
      Y y x'
  rw [← Finset.erase_eq, ← Finset.add_sum_erase X (B.edgeWeight X Y y) hy]
  ring

/-- **`ge0`'s regrouping**: `∑x∈X ∑x'∈X edgeWeight X Y x x' = ∑y∈X (weight
X Y y + edgeWeight X Y y y)`, splitting each inner sum's `X` into `X∖{y}`
(summing to `weight X Y y` by definition) and the singleton `{y}`
(contributing `edgeWeight X Y y y`). Lean counterpart of a step inside
Isabelle's `Red_5_4` (`Red_Steps.thy` lines 267–269). -/
theorem sum_Weight_eq_sum_weight_add_diag (X Y : Finset B.V) :
    ∑ x ∈ X, ∑ x' ∈ X, B.edgeWeight X Y x x' = ∑ y ∈ X, (B.weight X Y y + B.edgeWeight X Y y y) :=
        by
  apply Finset.sum_congr rfl
  intro y hy
  exact (B.weight_add_diag_eq_sum hy Y).symm

/-- **`ge0`**: `0 ≤ ∑y∈X (weight X Y y + edgeWeight X Y y y)`. Lean
counterpart of the `ge0` local fact inside Isabelle's `Red_5_4`
(`Red_Steps.thy` lines 265–269), combining `sum_Weight_ge0` with the
regrouping identity above. -/
theorem sum_weight_add_diag_ge0 (X Y : Finset B.V) :
    0 ≤ ∑ y ∈ X, (B.weight X Y y + B.edgeWeight X Y y y) := by
  rw [← B.sum_Weight_eq_sum_weight_add_diag]
  exact B.sum_Weight_ge0 X Y

/-- **`W1abs`**: `|edgeWeight X Y x y| ≤ 1`, for any `x,y`. Route: writing
`edgeWeight X Y x y = (card Y)⁻¹·(A - d·Bc)` with `A := card((Y.filter(Red.
Adj x)).filter(Red.Adj y))`, `Bc := card(Y.filter(Red.Adj x))`, `d :=
genDensity Red X Y`, both `A` and `Bc` are `≤ card Y` (filters of `Y`)
and `0 ≤ d ≤ 1` (`genDensity_nonneg`/`genDensity_le_one`), giving `-card
Y ≤ A - d·Bc ≤ card Y` directly. A self-contained derivation, simpler
than Isabelle's own (which goes via a separate abstract `S,T`-indexed
lemma using `card_mono`/`edge_card_le`). -/
theorem abs_Weight_le_one (X Y : Finset B.V) (x y : B.V) :
    |B.edgeWeight X Y x y| ≤ 1 := by
  unfold edgeWeight
  rcases Nat.eq_zero_or_pos Y.card with hY0 | hYpos
  · simp [hY0]
  have hYR : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYpos
  set A : ℝ := (((Y.filter (B.Red.Adj x)).filter (B.Red.Adj y)).card : ℝ) with hAdef
  set Bc : ℝ := ((Y.filter (B.Red.Adj x)).card : ℝ) with hBdef
  set d : ℝ := genDensity B.Red X Y with hddef
  have hAY : A ≤ (Y.card : ℝ) := by
    have h1 : ((Y.filter (B.Red.Adj x)).filter (B.Red.Adj y)).card ≤ Y.card :=
      le_trans (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
    rw [hAdef]; exact_mod_cast h1
  have hBY : Bc ≤ (Y.card : ℝ) := by
    have h1 : (Y.filter (B.Red.Adj x)).card ≤ Y.card := Finset.card_filter_le _ _
    rw [hBdef]; exact_mod_cast h1
  have hAnn : 0 ≤ A := by rw [hAdef]; positivity
  have hBnn : 0 ≤ Bc := by rw [hBdef]; positivity
  have hd0 : 0 ≤ d := genDensity_nonneg B.Red X Y
  have hd1 : d ≤ 1 := genDensity_le_one B.Red X Y
  have hub : A - d * Bc ≤ (Y.card : ℝ) := by nlinarith [hAY, mul_nonneg hd0 hBnn]
  have hlb : -(Y.card : ℝ) ≤ A - d * Bc := by
    nlinarith [hBY, hAnn, mul_le_mul_of_nonneg_right hd1 hBnn]
  have habs : |A - d * Bc| ≤ (Y.card : ℝ) := abs_le.mpr ⟨hlb, hub⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hYR)]
  calc (Y.card : ℝ)⁻¹ * |A - d * Bc| ≤ (Y.card : ℝ)⁻¹ * (Y.card : ℝ) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 1 := inv_mul_cancel₀ hYR.ne'

/-- **`W1`**: `edgeWeight X Y x y ≤ 1`. -/
theorem edgeWeight_le_one (X Y : Finset B.V) (x y : B.V) : B.edgeWeight X Y x y ≤ 1 :=
  (abs_le.mp (B.abs_Weight_le_one X Y x y)).2

/-- **`WW_le_cardX`**: `weight X Y y + edgeWeight X Y y y ≤ card X`, for
`y ∈ X`. Via `weight_add_diag_eq_sum` (turning the LHS into `∑x'∈X,
edgeWeight X Y y x'`) bounded termwise by `W1`. -/
theorem weight_add_diag_le_card {X : Finset B.V} {y : B.V} (hy : y ∈ X)
    (Y : Finset B.V) : B.weight X Y y + B.edgeWeight X Y y y ≤ (X.card : ℝ) := by
  rw [B.weight_add_diag_eq_sum hy Y]
  calc ∑ x' ∈ X, B.edgeWeight X Y y x' ≤ ∑ _x' ∈ X, (1 : ℝ) :=
        Finset.sum_le_sum (fun x' _ => B.edgeWeight_le_one X Y y x')
    _ = (X.card : ℝ) := by simp

/-- **`wgt_le_X1`**: `weight X Y x ≤ card X - 1`, for `x ∈ X`. Via
`weight`'s defining sum over `X∖{x}` bounded termwise by `W1`. -/
theorem weight_le_card_sub_one {X : Finset B.V} {x : B.V} (hx : x ∈ X)
    (Y : Finset B.V) : B.weight X Y x ≤ (X.card : ℝ) - 1 := by
  change ∑ x' ∈ X \ {x}, B.edgeWeight X Y x x' ≤ (X.card : ℝ) - 1
  have hle : ∑ x' ∈ X \ {x}, B.edgeWeight X Y x x' ≤ ∑ _x' ∈ X \ {x}, (1 : ℝ) :=
    Finset.sum_le_sum (fun x' _ => B.edgeWeight_le_one X Y x x')
  have hcard : (X \ {x}).card = X.card - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx), Finset.card_singleton]
  have hcardR : ((X \ {x}).card : ℝ) = (X.card : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one]
  simpa [hcardR] using hle

/-- **`RNX`**: `RN k (mOf l) < card X`, at a red/dboost step. Chains
`¬TerminationCondition`'s first disjunct (`not_term_not_manyBluish_of_
red_dboost`) with `mOf l ≤ ⌈l^(3/4)⌉` (`mOf_le_ceil_rpow34`) and
`RN`-monotonicity (`ramseyNumber_mono_right`). -/
theorem ramseyNumber_mOf_lt_card {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep,
    .dboostStep}) :
    ramseyNumber ![B.k, (mOf B.l)] < (B.xSeq i).card := by
  obtain ⟨hnt, -⟩ := B.not_term_not_manyBluish_of_red_dboost hi
  rw [TerminationCondition, not_or, not_le] at hnt
  have h2 : ramseyNumber ![B.k, (mOf B.l)] ≤ ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] :=
    ramseyNumber_mono_right (mOf_le_ceil_rpow34 B.l)
  omega

/-- **`weight_ge_0`**: `0 ≤ R·card X + (card X - R)·(weight X Y (cvx
i) + 1)`, where `R := RN k (mOf l)`. Lean counterpart of the final
local fact of this shape inside Isabelle's `Red_5_4` (`Red_Steps.thy`
lines 312–333). Route: split `ge0`'s sum over `XB := X.filter(bluish
X)` and `X∖XB`, bound the `XB` part by `card XB · card X` (`WW_le_
cardX`) and the `X∖XB` part by `(card X - card XB)·(weight(cvx i)+1)`
(`w_maximal`/`W1`, since every `y ∈ X∖XB` is central), then close with
one algebraic fact: `(card XB - R)·(card X - (weight(cvx i)+1)) ≤ 0`,
since `card XB < R` (negative first factor) and `weight(cvx i) ≤ card X
- 1` (nonnegative second factor) — `wgt_le_X1` applied at `cvx i`. This
single inequality replaces Isabelle's own longer `also have` chain. -/
theorem weight_ge_0 {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep}) :
    0 ≤ (ramseyNumber ![B.k, (mOf B.l)] : ℝ) * ((B.xSeq i).card : ℝ) +
      (((B.xSeq i).card : ℝ) - ramseyNumber ![B.k, (mOf B.l)]) *
        (B.weight (B.xSeq i) (B.ySeq i) (B.cvx i) + 1) := by
  classical
  obtain ⟨hnt, hmb⟩ := B.not_term_not_manyBluish_of_red_dboost hi
  set X := B.xSeq i with hXdef
  set Y := B.ySeq i with hYdef
  set XB := X.filter (B.bluish X) with hXBdef
  have hXBsub : XB ⊆ X := Finset.filter_subset _ _
  have hcardXB : XB.card < ramseyNumber ![B.k, (mOf B.l)] := by
    have h := (B.manyBluish_iff X).not.mp hmb
    rw [← hXBdef] at h
    omega
  have hwgtle : B.weight X Y (B.cvx i) ≤ (X.card : ℝ) - 1 :=
    B.weight_le_card_sub_one (B.chooseCentralVx_mem hnt hmb) Y
  have hcv_non_XB : ∀ y ∈ X \ XB, B.CentralVertex X y := fun y hy => by
    rw [Finset.mem_sdiff, hXBdef, Finset.mem_filter] at hy
    refine ⟨hy.1, ?_⟩
    by_contra hcon
    exact hy.2 ⟨hy.1, not_le.mp hcon |>.le⟩
  have hge0 := B.sum_weight_add_diag_ge0 X Y
  rw [← Finset.sum_sdiff hXBsub] at hge0
  have hboundXB : ∑ y ∈ XB, (B.weight X Y y + B.edgeWeight X Y y y) ≤ (XB.card : ℝ) * (X.card : ℝ)
      :=
    (Finset.sum_le_sum fun y hy => B.weight_add_diag_le_card (hXBsub hy) Y).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hboundcompl : ∑ y ∈ X \ XB, (B.weight X Y y + B.edgeWeight X Y y y) ≤
      ((X.card : ℝ) - XB.card) * (B.weight X Y (B.cvx i) + 1) := by
    rw [← Nat.cast_sub (Finset.card_le_card hXBsub), ← Finset.card_sdiff_of_subset hXBsub]
    refine (Finset.sum_le_sum (fun y hy => ?_)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
    linarith [B.weight_le_weight_cvx hi (hcv_non_XB y hy), B.edgeWeight_le_one X Y y y]
  have hcardXBR : (XB.card : ℝ) < ramseyNumber ![B.k, (mOf B.l)] := by exact_mod_cast hcardXB
  nlinarith [hge0.trans (add_le_add hboundcompl hboundXB),
    mul_nonpos_of_nonpos_of_nonneg
        (by linarith : (XB.card : ℝ) - ramseyNumber ![B.k, (mOf B.l)] ≤ 0)
      (by linarith : (0 : ℝ) ≤ (X.card : ℝ) - (B.weight X Y (B.cvx i) + 1))]

end Book

end CGMS

end Red54

/-!
### `Red_5_4`

Lean counterpart of Isabelle's `Red_5_4` itself (`Red_Steps.thy` lines
258–371), assembling the pieces above (`weight_ge_0`,
`ramseyNumber_mOf_lt_card`) with `ramseyNumber_ceil_rpow_ge_pow_mul` (`CGMS.RedSteps.Basic`) and
`BigRed54`'s numeric conjunct.
-/

section Red54Final

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Red_5_4`**: at a red or density-boost step `i`, given `BigRed54
B.l`, `weight X Y (cvx i) ≥ -card X / k^5` (`X := Xseq i`, `Y := Yseq
i`). Lean counterpart of Isabelle's `Red_5_4` (`Red_Steps.thy` lines
258–371). -/
theorem weight_centralVx_ge {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep})
    (big : BigRed54 B.l) :
    -((B.xSeq i).card : ℝ) / (B.k : ℝ) ^ 5 ≤ B.weight (B.xSeq i) (B.ySeq i) (B.cvx i) := by
  classical
  obtain ⟨hbig56, hk267⟩ := big
  set X := B.xSeq i with hXdef
  set Y := B.ySeq i with hYdef
  set R : ℕ := ramseyNumber ![B.k, (mOf B.l)] with hRdef
  set c : ℝ := (X.card : ℝ) with hcdef
  set k : ℝ := (B.k : ℝ) with hkdef
  set w : ℝ := B.weight X Y (B.cvx i) with hwdef
  -- `l > 1`, `k > 1`.
  have hl1 : B.l ≠ 1 := by
    rintro hl1
    obtain ⟨hcond1, -⟩ := hbig56
    rw [hl1] at hcond1
    norm_num [mOf, Real.one_rpow] at hcond1
  have hlpos := B.toNoCliques.l_pos
  have hl_gt1 : 1 < B.l := by omega
  have hk_gt1 : 1 < B.k := by have := B.l_le_k; omega
  have hkR1 : (1 : ℝ) < k := by rw [hkdef]; exact_mod_cast hk_gt1
  have hkR0 : (0 : ℝ) < k := by linarith
  -- `R ≥ 1`.
  have hRpos : 0 < R := ramseyNumber_pos (by omega) (Nat.ceil_pos.mpr
    (Real.rpow_pos_of_pos (by exact_mod_cast B.toNoCliques.l_pos) _))
  have hRR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRpos
  -- `RNX`, `weight_ge_0`.
  have hRNX : (R : ℝ) < c := by
    rw [hRdef, hcdef, hXdef]; exact_mod_cast B.ramseyNumber_mOf_lt_card hi
  have hwge0 : 0 ≤ (R : ℝ) * c + (c - R) * (w + 1) := B.weight_ge_0 hi
  -- `card X ≥ k^6 * R`.
  have hcardX_ge : k ^ 6 * (R : ℝ) ≤ c := by
    have h : B.k ^ 6 * R < X.card := lt_of_le_of_lt (ramseyNumber_ceil_rpow_ge_pow_mul B hbig56) (by
      have hnt := (B.not_term_not_manyBluish_of_red_dboost hi).1
      rw [TerminationCondition, not_or, not_le] at hnt
      exact hnt.1)
    rw [hkdef, hcdef]
    exact_mod_cast h.le
  -- `k267`, `k_le`.
  have hk267' : k + 2 * k ^ 6 ≤ k ^ 7 := by rw [hkdef]; exact hk267 B.k B.l_le_k
  have hkle : k ^ 6 + ((R : ℝ) * k + (R : ℝ) * k ^ 6) ≤ 1 + (R : ℝ) * k ^ 7 := by
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.zero_le R
    have hprod1 : (R : ℝ) * (k + 2 * k ^ 6) ≤ (R : ℝ) * k ^ 7 :=
      mul_le_mul_of_nonneg_left hk267' hR0
    have hprod2 : (0 : ℝ) ≤ k ^ 6 * ((R : ℝ) - 1) :=
      mul_nonneg (by positivity) (by linarith [hRR1])
    nlinarith [hprod1, hprod2]
  -- `e := card X - k^6·R ≥ 0`, `D := R·(k^6-1-k^5) - k^5`.
  set e : ℝ := c - k ^ 6 * R with hedef
  set D : ℝ := (R : ℝ) * (k ^ 6 - 1 - k ^ 5) - k ^ 5 with hDdef
  have he0 : 0 ≤ e := by rw [hedef]; linarith [hcardX_ge]
  -- The two key nonneg products, both consequences of `hkle`/`cardX_ge`.
  have hDslack : 0 ≤ k * D + 1 := by rw [hDdef]; nlinarith [hkle]
  have hA : 0 ≤ k ^ 5 * (R : ℝ) * (k * D + 1) := mul_nonneg (by positivity) hDslack
  have hb1 : (1 : ℝ) ≤ k ^ 7 * (R : ℝ) := by
    have h7 : (1 : ℝ) ≤ k ^ 7 := one_le_pow₀ hkR1.le
    nlinarith [h7, hRR1]
  have hB : 0 ≤ k * (k ^ 6 * (R : ℝ) + D + e) := by
    have hb3 : (0 : ℝ) ≤ k * e := mul_nonneg hkR0.le he0
    have hb2 : (-1 : ℝ) ≤ k * D := by linarith [hDslack]
    nlinarith [hb1, hb2, hb3]
  have hB' : 0 ≤ k ^ 6 * (R : ℝ) + D + e := by nlinarith [hB, hkR0]
  have hstar : k ^ 5 * ((R : ℝ) * c + c - R) ≤ c * (c - R) := by
    have hAB : 0 ≤ k ^ 5 * (R : ℝ) * (k * D + 1) + e * (k ^ 6 * (R : ℝ) + D + e) :=
      add_nonneg hA (mul_nonneg he0 hB')
    have hcE : c = k ^ 6 * (R : ℝ) + e := by rw [hedef]; ring
    rw [hDdef] at hAB
    nlinarith [hAB, hcE]
  -- Combine `hstar` with `hwge0` to finish.
  have hk5pos : 0 < k ^ 5 := by positivity
  have hcR0 : 0 < c - (R : ℝ) := by linarith [hRNX]
  change -c / k ^ 5 ≤ w
  rw [div_le_iff₀ hk5pos]
  nlinarith [hwge0, hstar, hcR0, hk5pos, mul_pos hk5pos hcR0]

end Book

end CGMS

end Red54Final

/-!
### `Red_5_1`

Lean counterpart of Isabelle's `Red_5_1` itself (`Red_Steps.thy` lines
543–782): the top-level
theorem, assembling `red51_setup` and the case split on the
`edgeWeight`-sum threshold into `red51True` (the `True` branch)
or the `False`-branch chain `red51_fact15` → `red51_NBX_nonempty` →
`red51_red_bound` → `red51_fact16`/`card_cvx_Neighbours`/`weight_centralVx_ge`/
`red51_alpha_le_1`/`red51_dagger`/`red51_fact_B_chain` →
`red51_beta_facts` → `red51_false_branch`. Pure
assembly of these pieces.
-/

section Red51

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Red_5_1`**: at a red or density-boost step `i`, given `Big_Red_
5_1 μ l`, either `red_density NRX NRY ≥ pseq i - alpha(hgt(pseq i))`,
or `red_density NBX NRY ≥ pseq i + (1-ε)·((1-β)/β)·alpha(hgt(pseq i))`
with `β > 0` (`NRX := (xSeq i).filter (Red.Adj (cvx i))`, `NBX :=
(Xseq i).filter (Blue.Adj (cvx i))`, `NRY := (Yseq i).filter (Red.Adj
(cvx i))`, `β := |NBX| / |Xseq i|`). Lean counterpart of Isabelle's
`Red_5_1` (`Red_Steps.thy` lines 543–782). -/
theorem redDensity_dichotomy {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep})
    (big : BigRed51 B.μ B.l) :
    genDensity B.Red ((B.xSeq i).filter (B.Red.Adj (B.cvx i)))
        ((B.ySeq i).filter (B.Red.Adj (B.cvx i))) ≥
      B.pseq i - B.alpha (B.hgt (B.pseq i)) ∨
    (genDensity B.Red ((B.xSeq i).filter (B.Blue.Adj (B.cvx i)))
          ((B.ySeq i).filter (B.Red.Adj (B.cvx i))) ≥
        B.pseq i + (1 - eps B.k) *
            ((1 - ((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card / ((B.xSeq i).card : ℝ)) /
              (((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card / ((B.xSeq i).card : ℝ))) *
          B.alpha (B.hgt (B.pseq i)) ∧
      0 < ((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card / ((B.xSeq i).card : ℝ)) := by
  obtain ⟨hk256, hk4X, hxX, hdisjNRXNRY, hdisjNBXNRY, hNRXpos, hNRYpos, hY0, hcardNRBX⟩ :=
    B.red51_setup hi big
  have hbig54 : BigRed54 B.l := big.2.2.2.1
  set X := B.xSeq i with hXdef
  set Y := B.ySeq i with hYdef
  set x := B.cvx i with hxdef
  have hpeq : B.pseq i = genDensity B.Red X Y := rfl
  have hXpos : 0 < X.card := Finset.card_pos.mpr ⟨x, hxX⟩
  have hRed54 : -(X.card : ℝ) / (B.k : ℝ) ^ 5 ≤ B.weight X Y x := B.weight_centralVx_ge hi hbig54
  have hk1 : (1 : ℝ) ≤ (B.k : ℝ) := by exact_mod_cast (by omega : 1 ≤ B.k)
  have hXk : (B.k : ℝ) < X.card := lt_of_le_of_lt (le_self_pow₀ hk1 (by norm_num)) hk4X
  have hYNRY := B.red51_Y_NRY hi hk256 hxX
  rw [← hYdef, ← hxdef] at hYNRY
  by_cases hthresh :
      (∑ y ∈ X.filter (B.Red.Adj x), B.edgeWeight X Y x y) ≥
        -(B.alpha (B.hgt (genDensity B.Red X Y))) *
          (X.filter (B.Red.Adj x)).card * (Y.filter (B.Red.Adj x)).card / Y.card
  · left
    rw [hpeq]
    exact B.red51True hY0 hNRXpos hNRYpos hthresh
  · right
    have h15 := B.red51_fact15 hthresh
    have hNBXne := B.red51_NBX_nonempty hk256 hXk hY0 hYNRY hcardNRBX hRed54 h15
    have hNBXpos : 0 < (X.filter (B.Blue.Adj x)).card := Finset.card_pos.mpr hNBXne
    have hRedBound := B.red51_red_bound hY0 h15
    have hfact16 := B.red51_fact16 hNBXpos hNRYpos hRedBound
    have hcvx := B.card_cvx_Neighbours hi
    rw [← hXdef, ← hxdef] at hcvx
    have halphale1 := B.red51_alpha_le_1 hi
    rw [hpeq] at halphale1
    have hdagger := B.red51_dagger (genDensity B.Red X Y) hXpos hcvx.1 big
    have hfactBchain := B.red51_fact_B_chain hk4X hY0 hNRYpos hXpos hNBXpos hYNRY hRed54 halphale1
    have hcNRX := (B.red51_beta_facts hNBXne hXpos hcardNRBX).2.1
    rw [hpeq]
    exact B.red51_false_branch hNBXne hXpos hcNRX hfact16 hfactBchain hdagger

end Book

end CGMS

end Red51

/-!
### `Red_5_2`

Lean counterpart of Isabelle's `Red_5_2` (`Red_Steps.thy` lines
787–831): at a
density-boost step `i`, `Red_5_1`'s disjunction collapses to its
second (`NBX`) branch, since the first branch is exactly `Reddish X Y p
x` — and a density-boost step is *defined* by `¬ Reddish` — while the
next state `(Xseq (i+1), Yseq (i+1))` at a density-boost step is
*exactly* `(NBX, NRY)` (`nextState`'s density-boost case), so no
`≤`-relaxation is needed the way Isabelle's own proof takes (via `SUC`
plus `stepper_XYseq`).
-/

section Red52

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Red_5_2`**: at a density-boost step `i`, `pseq (i+1) - pseq i ≥
(1-ε)·((1-β)/β)·alpha(hgt(pseq i))` and `β > 0`, where `β := |NBX| /
|Xseq i|`, `NBX := (Xseq i).filter (Blue.Adj (cvx i))`. Lean
counterpart of Isabelle's `Red_5_2` (`Red_Steps.thy` lines 787–831). -/
theorem pseq_succ_sub_ge_of_dboostStep {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dboostStep})
    (big : BigRed51 B.μ B.l) :
    B.pseq (i + 1) - B.pseq i ≥ (1 - eps B.k) *
        ((1 - ((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card / ((B.xSeq i).card : ℝ)) /
          (((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card / ((B.xSeq i).card : ℝ))) *
        B.alpha (B.hgt (B.pseq i)) ∧
      0 < ((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card / ((B.xSeq i).card : ℝ) := by
  have hiRD : i ∈ B.StepClass {StepKind.redStep, .dboostStep} :=
    B.mem_stepClass_iff.mpr (Or.inr (B.mem_stepClass_iff.mp hi))
  have hR51 := B.redDensity_dichotomy hiRD big
  obtain ⟨hnt, hodd, hmb, hnred⟩ := (B.stepperKind_eq_dboostStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .dboostStep i).mp hi)
  set X := B.xSeq i with hXdef
  set Y := B.ySeq i with hYdef
  set x := B.cvx i with hxdef
  have hxeq : x = B.chooseCentralVx X Y := by rw [hxdef, hXdef, hYdef]; rfl
  have hpeq : B.pseq i = genDensity B.Red X Y := rfl
  have hnred' : ¬ B.Reddish X Y (genDensity B.Red X Y) x := by rw [hxeq]; exact hnred
  have hnotFirst : ¬ genDensity B.Red (X.filter (B.Red.Adj x)) (Y.filter (B.Red.Adj x)) ≥
      genDensity B.Red X Y - B.alpha (B.hgt (genDensity B.Red X Y)) := by
    unfold Reddish at hnred'
    exact hnred'
  have hSecond := hR51.resolve_left (by rw [hpeq]; exact hnotFirst)
  -- The next state at a density-boost step is exactly `(NBX, NRY, A, insert x Bs)`.
  have hXsucc : B.xSeq (i + 1) = X.filter (B.Blue.Adj x) := by
    change (B.stepper (i + 1)).1 = X.filter (B.Blue.Adj x)
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · unfold nextState
      dsimp only
      split_ifs with hmb' hred'
      · exact absurd hmb' hmb
      · exact absurd hred' hnred'
      · rfl
  have hYsucc : B.ySeq (i + 1) = Y.filter (B.Red.Adj x) := by
    change (B.stepper (i + 1)).2.1 = Y.filter (B.Red.Adj x)
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · unfold nextState
      dsimp only
      split_ifs with hmb' hred'
      · exact absurd hmb' hmb
      · exact absurd hred' hnred'
      · rfl
  have hpsucceq : B.pseq (i + 1) =
      genDensity B.Red (X.filter (B.Blue.Adj x)) (Y.filter (B.Red.Adj x)) := by
    change genDensity B.Red (B.xSeq (i + 1)) (B.ySeq (i + 1)) = _
    rw [hXsucc, hYsucc]
  rw [hpeq] at hSecond
  rw [hpeq, hpsucceq]
  constructor
  · linarith [hSecond.1]
  · exact hSecond.2

end Book

end CGMS

end Red52

/-!
### `Red_5_3`

Lean counterpart of Isabelle's `Red_5_3` (`Red_Steps.thy` lines
858–903): at a
density-boost step `i` given `Big_Red_5_3 μ l`, `pseq (i+1) ≥ pseq i`
and `β ≥ 1/k^2` (`β := |NBX| / |Xseq i|`), by combining `Red_5_2`,
`Red_5_7a`, and `Big_Red_5_3`'s own numeric bounds
through a chain of division-clearing steps.
-/

section Red53

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Red_5_3`**: at a density-boost step `i` given `Big_Red_5_3 μ l`,
`pseq (i+1) ≥ pseq i` and `β ≥ 1/k^2`, where `β := |NBX| / |Xseq i|`,
`NBX := (xSeq i).filter (Blue.Adj (cvx i))`. Lean counterpart of
Isabelle's `Red_5_3` (`Red_Steps.thy` lines 858–903). -/
theorem pseq_le_succ_and_beta_ge_of_dboostStep {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dboostStep})
    (big : BigRed53 B.μ B.l) :
    B.pseq (i + 1) ≥ B.pseq i ∧
      ((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card / ((B.xSeq i).card : ℝ) ≥
        1 / (B.k : ℝ) ^ 2 := by
  have hbig51 : BigRed51 B.μ B.l := big.1
  obtain ⟨hk1, -, hkbound⟩ := big.2 B.k B.l_le_k
  have hR52 := B.pseq_succ_sub_ge_of_dboostStep hi hbig51
  set X := B.xSeq i with hXdef
  set x := B.cvx i with hxdef
  set β := ((X.filter (B.Blue.Adj x)).card : ℝ) / X.card with hβdef
  set p := B.pseq i with hpdef
  set a := B.alpha (B.hgt p) with hadef
  have hβpos : 0 < β := hR52.2
  have hR52' : B.pseq (i + 1) - p ≥ (1 - eps B.k) * ((1 - β) / β) * a := hR52.1
  have hXpos : 0 < X.card := by
    by_contra hle
    push Not at hle
    have hX0 : X.card = 0 := Nat.le_zero.mp hle
    rw [hβdef, hX0] at hβpos
    simp at hβpos
  have hβle1 : β ≤ 1 := by
    rw [hβdef, div_le_one (by exact_mod_cast hXpos)]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ X)
  have hkRpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast (by omega : 0 < B.k)
  have hepslt1 : eps B.k < 1 := eps_lt_one hk1
  have hepspos : 0 < eps B.k := eps_pos (by omega : 0 < B.k)
  have hapos : eps B.k / (B.k : ℝ) ≤ a := B.eps_div_le_alpha_hgt p
  have hsuccle1 : B.pseq (i + 1) ≤ 1 := by unfold pseq; exact genDensity_le_one _ _ _
  have hppos : 0 ≤ p := by rw [hpdef]; unfold pseq; exact genDensity_nonneg _ _ _
  have hAnonneg : 0 ≤ (1 - eps B.k) * ((1 - β) / β) :=
    mul_nonneg (by linarith) (div_nonneg (by linarith) hβpos.le)
  refine ⟨by nlinarith [hR52', mul_nonneg hAnonneg (B.alpha_nonneg (B.hgt p))], ?_⟩
  -- `β ≥ 1/k^2`: `(1-ε)·((1-β)/β)·(ε/k) ≤ 1` gives `1/β ≤ k/ε/(1-ε) + 1 ≤ k^2`
  have h1 : (1 - eps B.k) * ((1 - β) / β) * (eps B.k / (B.k : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hapos hAnonneg).trans (by linarith)
  have hk : (1 - eps B.k) * ((1 - β) / β) * eps B.k ≤ B.k :=
    calc _ = (1 - eps B.k) * ((1 - β) / β) * (eps B.k / (B.k : ℝ)) * B.k := by field_simp
      _ ≤ 1 * B.k := by gcongr
      _ = B.k := one_mul _
  have h2 : (1 - β) / β ≤ (B.k : ℝ) / eps B.k / (1 - eps B.k) := by
    rw [le_div_iff₀ (by linarith), le_div_iff₀ hepspos]
    linarith
  have h3 : 1 / β ≤ (B.k : ℝ) ^ 2 := by
    have : (1 - β) / β = 1 / β - 1 := by field_simp
    linarith [hkbound]
  rw [ge_iff_le, div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ hβpos).1 h3]

end Book

end CGMS

end Red53
