/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.CloserToDiagonal.HighDensity
public import LeanPool.CGMS.FarFromDiagonal.Lemma
import LeanPool.CGMS.Ramsey.Bounds
import Mathlib.Tactic.Positivity.Finset

/-!
# Paulson's `Closer_10_1`: the main theorem closer to the diagonal

Paulson's variant of Theorem 10.1 (`Closer_10_1` in Isabelle) bounds the Ramsey number `R(k,l)` by
`exp(-δk+3)·(k+l choose l)` with `δ := γ/40`, `γ := l/(k+l) ≤ 1/5`. The proof is by cases on
`γ ≤ 1/10`. For `γ ≤ 1/10` the bound follows from Paulson's `Far_9_1`
(`ramseyNumber_le_exp_mul_choose_far`).
For `γ > 1/10` the proof is
by contradiction and uses a cardinality-capped maximal good Blue clique `W` (see
`CGMS.CloserToDiagonal.Preliminaries`) and its common Blue neighbourhood `U`, with a split on
`m := card W` against `max_m`: either it recurses into Lemma 10.2 (`closer101_case1`, in
`CGMS.CloserToDiagonal.HighDensity`) or into `Far_9_1` (`closer101_case2`). This file proves the
cases `closer101_case2` and `closer101_case_le_tenth`, the top-level assembly
`ramseyNumber_le_exp_mul_choose_closer`, and the
removal of its `Big`-type hypotheses, `closer101_unconditional`.

This file translates part of the Isabelle theory `Closer_To_Diagonal.thy` (lines 295–862) from
L. C. Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.ramseyNumber_le_exp_mul_choose_closer`: Paulson's bound, `RN k l ≤ exp(-δk+3)·(k+l choose
l)`.
* `CGMS.NoCliques.closer101_case2`: the recursion of `Closer_10_1` into `Far_9_1` (case
  `m = max_m`).
* `CGMS.closer101_case_le_tenth`: `Closer_10_1` in the case `γ ≤ 1/10`.
* `CGMS.ramseyNumber_le_add_choose`: the classical bound `RN k l ≤ (k+l choose l)`.
* `CGMS.BigCloser101`: the conjunction of the `Big`-type hypotheses of
  `ramseyNumber_le_exp_mul_choose_closer`.
* `CGMS.okFun101`: the correction function `ok_fun_10_1`.
* `CGMS.closer101_unconditional`: `Closer_10_1` without the `Big`-type hypotheses.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `Closer_10_1` case 2's `Far_9_1` recursion

Lean counterpart of `Closer_To_Diagonal.thy` lines 759–807 (inside `Closer_10_1`'s case `γ>1/10`,
case 2: `1/10-1/k ≤ γ' ≤ 1/10`, `m = max_m`): it recurses into `ramseyNumber_le_exp_mul_choose_far`
on the `(l-m,k)` instance
to get `RN k (l-m) ≤ exp(-γ'k/20+1)·(k+(l-m) choose(l-m))`, chains this down to
`n·(bare ULBR)(m)-m ≤ card U` (needing a second, `exp 2`-tight preamble fact, the third conjunct
of `closer101_preamble_gt_tenth`), then applies `NoCliques.red_blue_ramsey` to `U` directly
(Isabelle's `Red_Blue_RN`) to extract a Blue `(l-m)`-clique in `U` (the Red branch is impossible,
since `P.noRedClique` forbids a Red `k`-clique anywhere), and closes via `extend_blue_clique`
exactly as in the tail of `closer101_case1`.
-/

section Closer101Case2

namespace CGMS

open SimpleGraph

/-- In `ramseyNumber_le_exp_mul_choose_closer` case 2 (`1/10 - 1/k ≤ γ' ≤ 1/10`), the smaller
instance
`l' = l - w` has `γ' ≥ 0.07` and `l' > k/10 ≥ (2/5) l`, so `ramseyNumber_le_exp_mul_choose_far`'s
size
threshold `(10/11)·γ'·l'` dominates `ramseyNumber_le_exp_mul_choose_closer`'s `(4/11)·min γ 0.07·l`
(Isabelle's `γ0 = min γ 0.07` composed with `Big101c`'s `l' ≥ ⌊2/5·l⌋`). -/
private theorem closerGuard_le_far91Guard (l k w : ℕ) (hw : w < l) (hk36 : 36 ≤ k) (hl4k : 4 * l ≤
    k)
    (hbig101b : Big101b k)
    (h110 : 1 / 10 - 1 / (k : ℝ) ≤ ((l : ℝ) - w) / (((k : ℝ) + l) - w)) :
    CloserGuard l k ≤ Far91Guard (l - w) k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by positivity
  have hwR : (w : ℝ) < l := by exact_mod_cast hw
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hl4kR : (4 : ℝ) * l ≤ k := by exact_mod_cast hl4k
  have hk36R : (36 : ℝ) ≤ k := by exact_mod_cast hk36
  have hklmpos : (0 : ℝ) < (k : ℝ) + l - w := by linarith
  have hk10ltR := closer101_k_div_ten_lt hkR hklmpos hbig101b h110 (by ring)
  have hcast : ((l - w : ℕ) : ℝ) = (l : ℝ) - w := by rw [Nat.cast_sub hw.le]
  have hγ' : ((l - w : ℕ) : ℝ) / ((k : ℝ) + ((l - w : ℕ) : ℝ)) =
      ((l : ℝ) - w) / (((k : ℝ) + l) - w) := by rw [hcast]; ring
  have h1k : 1 / (k : ℝ) ≤ 1 / 36 := one_div_le_one_div_of_le (by norm_num) hk36R
  have hγ'ge : (7 : ℝ) / 100 ≤ ((l - w : ℕ) : ℝ) / ((k : ℝ) + ((l - w : ℕ) : ℝ)) := by
    rw [hγ']; linarith [h110, h1k]
  have hl'ge : (2 : ℝ) / 5 * l ≤ ((l - w : ℕ) : ℝ) := by rw [hcast]; linarith [hk10ltR, hl4kR]
  unfold CloserGuard Far91Guard
  have hmin : min ((l : ℝ) / ((k : ℝ) + l)) (7 / 100) ≤ 7 / 100 := min_le_right _ _
  have hmul := mul_nonneg (sub_nonneg.mpr hγ'ge) (sub_nonneg.mpr hl'ge)
  have hmin' := mul_le_mul_of_nonneg_right hmin hl0
  nlinarith [hmul, hmin', hγ'ge, hl'ge]


namespace NoCliques

variable (P : NoCliques.{0})

/-- **`Closer_10_1` case 2's `Far_9_1` recursion**. Lean counterpart of
`Closer_To_Diagonal.thy` lines 759–807. -/
theorem closer101_case2 {W U : Finset P.V}
    (hUdef : U = Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w))
    (hWgood : P.isGoodClique101 P.n W)
    (hl9 : 9 ≤ P.l)
    (hγ15 : (P.l : ℝ) / ((P.k : ℝ) + P.l) ≤ 1 / 5)
    (h110 : 1 / 10 - 1 / (P.k : ℝ) ≤ ((P.l : ℝ) - W.card) / ((P.k + P.l : ℝ) - W.card))
    (hγ'le10 : ((P.l : ℝ) - W.card) / ((P.k + P.l : ℝ) - W.card) ≤ 1 / 10)
    (hk36 : 36 ≤ P.k) (hl4k : 4 * P.l ≤ P.k) (hbig101a : Big101a P.k) (hbig101b : Big101b P.k)
    (hln10 : NumericLog10)
    (hnexp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k))
    (hn2exp_gt2 : ((P.k + P.l).choose P.l : ℝ) * Real.exp 2 <
      (P.n : ℝ) / 2 * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k))
    (basis : BookBasis) (hp0min91 : basis.p0Min ≤ 1 - (1 / 10) * (1 + 1 / 15))
    (hnum : NumericExpOneTwentieth) (hnumlog : Book.NumericLogBound)
    (hbook : BookSizeConditions basis P.k)
    (hbigX75 : ∀ m, m < P.l - W.card →
        Far91Guard (P.l - W.card) P.k ≤ ((P.l - W.card - m : ℕ) : ℝ) →
      BigX75 (((P.l - W.card - m : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card - m : ℕ) : ℝ)))
        (P.l - W.card - m))
    (hbig53 : ∀ m, m < P.l - W.card → Far91Guard (P.l - W.card) P.k ≤ ((P.l - W.card - m : ℕ) : ℝ) →
      BigRed53 (((P.l - W.card - m : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card - m : ℕ) : ℝ)))
        (P.l - W.card - m))
    (hbig41 : ∀ m, m < P.l - W.card → Far91Guard (P.l - W.card) P.k ≤ ((P.l - W.card - m : ℕ) : ℝ) →
      BigBlue41 (((P.l - W.card - m : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card - m : ℕ) : ℝ)))
        (P.l - W.card - m))
    (hbigzz81 : ∀ m, m < P.l - W.card →
        Far91Guard (P.l - W.card) P.k ≤ ((P.l - W.card - m : ℕ) : ℝ) →
      BigZZ81 (((P.l - W.card - m : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card - m : ℕ) : ℝ)))
        (P.l - W.card - m))
    (hbigY65B : ∀ m, m < P.l - W.card →
        Far91Guard (P.l - W.card) P.k ≤ ((P.l - W.card - m : ℕ) : ℝ) →
        BigY65Bblue (P.l - W.card - m))
    (hbigX71 : ∀ m, m < P.l - W.card →
        Far91Guard (P.l - W.card) P.k ≤ ((P.l - W.card - m : ℕ) : ℝ) →
      BigX71 (((P.l - W.card - m : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card - m : ℕ) : ℝ)))
        (P.l - W.card - m))
    (hnum93 : ∀ m, m < P.l - W.card → Far91Guard (P.l - W.card) P.k ≤ ((P.l - W.card - m : ℕ) : ℝ) →
      BigFar93Numeric (((P.l - W.card - m : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card - m : ℕ) : ℝ)))
        P.k)
    (hok95b : ∀ m, m < P.l - W.card → Far91Guard (P.l - W.card) P.k ≤ ((P.l - W.card - m : ℕ) : ℝ) →
        0 ≤ okFun95b basis.p0Min P.k +
      (((P.l - W.card - m : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card - m : ℕ) : ℝ))) * P.k / 60)
    (hall : ∀ m, m < P.l - W.card → Far91Guard (P.l - W.card) P.k ≤ ((P.l - W.card - m : ℕ) : ℝ) →
        ∀ B : Book.{0}, B.basis = basis → B.k = P.k →
        B.l = P.l - W.card - m →
        B.μ = (((P.l - W.card - m : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card - m : ℕ) : ℝ))) →
      PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)) :
    False := by
  have hml : W.card < P.l := P.isGoodClique101_card_lt hWgood
  have hkR : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast (show 0 < P.k by omega)
  have hmlR : (W.card : ℝ) < P.l := by exact_mod_cast hml
  have hklmpos : (0 : ℝ) < (P.k : ℝ) + P.l - W.card := by linarith
  have hk10ltR := closer101_k_div_ten_lt hkR hklmpos hbig101b h110 (by ring)
  have hk10le : P.k / 10 ≤ P.l - W.card := by
    have h1 : ((P.k / 10 : ℕ) : ℝ) ≤ (P.k : ℝ) / 10 := Nat.cast_div_le
    have h2 : ((P.k / 10 : ℕ) : ℝ) ≤ ((P.l - W.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hml.le]; linarith
    exact_mod_cast h2
  have hl3' : 3 ≤ P.l - W.card := by have := hl9; omega
  -- `γ'` in `ℕ`-subtraction form (as in `ramseyNumber_le_exp_mul_choose_far`) versus
  -- real-subtraction form (as in `h110`)
  have hgoal_eq : ((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ)) =
      ((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card) := by
    rw [Nat.cast_sub hml.le]; ring
  set γ' : ℝ := ((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ)) with hγ'def
  have hfar91 := ramseyNumber_le_exp_mul_choose_far (P.l - W.card) P.k hl3' (hgoal_eq.trans_le
      hγ'le10) basis hp0min91 hnum
    hnumlog hbook hbigX75
    hbig53 hbig41 hbigzz81 hbigY65B hbigX71 hnum93 hok95b hall
  set PM : ℝ := ∏ j ∈ Finset.range W.card, ((P.l : ℝ) - j) / ((P.k : ℝ) + P.l - j) with hPMdef
  have hPMpos : (0 : ℝ) < PM := Finset.prod_pos fun i hi => by
    have : (i : ℝ) < P.l := by exact_mod_cast (Finset.mem_range.1 hi).trans hml
    exact div_pos (by linarith) (by linarith)
  have hklchoose := kl_choose P.l P.k W.card hml
  rw [show P.k + P.l - W.card = P.k + (P.l - W.card) by omega, ← hPMdef] at hklchoose
  have heq : ((P.k + (P.l - W.card)).choose (P.l - W.card) : ℝ) =
      ((P.k + P.l).choose P.l : ℝ) * PM := by
    rw [hklchoose]; field_simp
  rw [heq, show -(γ' / 20) * (P.k : ℝ) + 1 = -(γ' * (P.k : ℝ) / 20) + 1 by ring] at hfar91
  -- `exp(δk)·exp(-(γ'/20)k+1)·exp(-2) ≤ 1`, from `δk ≤ k/200` and `γ'k/20 ≥ k/200 - 1/20`
  have hδk_le : ((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k ≤ (P.k : ℝ) / 200 := by
    linarith [mul_le_mul_of_nonneg_right hγ15 hkR.le]
  have hmul : (1 / 10 - 1 / (P.k : ℝ)) * ((P.k : ℝ) / 20) ≤ γ' * ((P.k : ℝ) / 20) :=
    mul_le_mul_of_nonneg_right (h110.trans_eq hgoal_eq.symm) (by positivity)
  have heqk20 : (1 / 10 - 1 / (P.k : ℝ)) * ((P.k : ℝ) / 20) = (P.k : ℝ) / 200 - 1 / 20 := by
    field_simp; ring
  have hexpexp : Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k) *
      Real.exp (-(γ' * (P.k : ℝ) / 20) + 1) * Real.exp (-2) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact (Real.exp_le_exp.2 (by linarith)).trans_eq Real.exp_zero
  -- `(k+l choose l) < (n/2)·exp(δk)·exp(-2)`, from `hn2exp_gt2`
  have hchooseBound : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) / 2 * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k) * Real.exp (-2) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos 2)]
    linarith
  have hUMM := closer101_n_ulb_gt_l1m hml hk36 hl4k hbig101a hln10 hγ15 hk10le hnexp_gt
  rw [← hPMdef] at hUMM
  have hchain : (ramseyNumber ![P.k, (P.l - W.card)] : ℝ) < (P.n : ℝ) * PM - W.card :=
    calc (ramseyNumber ![P.k, (P.l - W.card)] : ℝ)
        ≤ Real.exp (-(γ' * (P.k : ℝ) / 20) + 1) * (((P.k + P.l).choose P.l : ℝ) * PM) := hfar91
      _ < Real.exp (-(γ' * (P.k : ℝ) / 20) + 1) *
          ((P.n : ℝ) / 2 * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k) *
            Real.exp (-2) * PM) := by gcongr
      _ = (P.n : ℝ) / 2 *
          (Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k) *
            Real.exp (-(γ' * (P.k : ℝ) / 20) + 1) * Real.exp (-2)) * PM := by ring
      _ ≤ (P.n : ℝ) / 2 * 1 * PM :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexpexp (by positivity)) hPMpos.le
      _ ≤ (P.n : ℝ) * PM - W.card := by linarith
  have hcardU : (P.n : ℝ) * PM - W.card ≤ (U.card : ℝ) := by
    rw [hUdef, hPMdef]; exact hWgood.2
  obtain ⟨K, hKsub, hKred | hKblue⟩ := P.red_blue_ramsey
    (by exact_mod_cast (hchain.trans_le hcardU).le : ramseyNumber ![P.k, (P.l - W.card)] ≤ U.card)
  · exact P.noRedClique ⟨K, hKred⟩
  · have hUW : Disjoint U W := by
      rw [Finset.disjoint_left]
      intro v hvU hvW
      rw [hUdef, Finset.mem_filter] at hvU
      exact P.Blue.irrefl (hvU.2 v hvW)
    exact P.noBlueClique (P.extend_blue_clique hWgood.1 hKblue.isClique (hUdef ▸ hKsub)
      (hUW.mono_left hKsub) (by rw [hKblue.card_eq]; omega))

end NoCliques

end CGMS

end Closer101Case2

/-!
### `Closer_10_1`, case `γ ≤ 1/10`

Lean counterpart of Isabelle's `Closer_To_Diagonal.thy` lines 323–339 (inside `Closer_10_1`'s
`show False` case split on `γ ≤ 1/10`): the short case, reusing `Far_9_1`
(`ramseyNumber_le_exp_mul_choose_far`) almost
directly: `RN k l ≤ exp(-(γ/20)k+1)·(k+l choose l) ≤ exp(-δk+3)·(k+l choose l)` (`δ := γ/40`), via
`δ/20 ≥ δ` monotonicity algebra.
-/

section Closer101CaseLeTenth

namespace CGMS

open SimpleGraph

open Classical in
/-- **`Closer_10_1`, case `γ ≤ 1/10`**. Lean counterpart of Isabelle's
`Closer_To_Diagonal.thy` lines 323–339. -/
private theorem closer101_case_le_tenth (l k : ℕ) (hl9 : 9 ≤ l)
    (hγ10 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 10)
    (basis : BookBasis) (hp0min91 : basis.p0Min ≤ 1 - (1 / 10) * (1 + 1 / 15))
    (hnum : NumericExpOneTwentieth) (hnumlog : Book.NumericLogBound)
    (hbook : BookSizeConditions basis k)
    (hbigX75 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigX75 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbig53 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigRed53 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbig41 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigBlue41 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbigzz81 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigZZ81 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbigY65B : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → BigY65Bblue (l - m))
    (hbigX71 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigX71 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hnum93 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigFar93Numeric (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) k)
    (hok95b : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → 0 ≤ okFun95b basis.p0Min k +
      (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) * k / 60)
    (hall : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → ∀ B : Book.{0}, B.basis = basis →
        B.k = k → B.l = l - m →
        B.μ = (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) →
      PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)) :
    (ramseyNumber ![k, l] : ℝ) ≤
      Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 40) * k + 3) * ((k + l).choose l : ℝ) := by
  have ⟨mono, ineq85, hub, hk16, big39, big42a, big42b, bigY62_1, bigY62_2, big13,
    hp0Min⟩ := hbook
  have hCG : CloserGuard l k ≤ Far91Guard l k := by
    unfold CloserGuard Far91Guard
    have hmin : min ((l : ℝ) / ((k : ℝ) + l)) (7 / 100) ≤ (l : ℝ) / ((k : ℝ) + l) := min_le_left _ _
    have hγ0 : (0 : ℝ) ≤ (l : ℝ) / ((k : ℝ) + l) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hfar91 := ramseyNumber_le_exp_mul_choose_far l k (by omega) hγ10 basis hp0min91 hnum hnumlog
      hbook
    (fun m hm hg => hbigX75 m hm (hCG.trans hg)) (fun m hm hg => hbig53 m hm (hCG.trans hg))
    (fun m hm hg => hbig41 m hm (hCG.trans hg)) (fun m hm hg => hbigzz81 m hm (hCG.trans hg))
    (fun m hm hg => hbigY65B m hm (hCG.trans hg)) (fun m hm hg => hbigX71 m hm (hCG.trans hg))
    (fun m hm hg => hnum93 m hm (hCG.trans hg)) (fun m hm hg => hok95b m hm (hCG.trans hg))
    (fun m hm hg => hall m hm (hCG.trans hg))
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hγnn : (0 : ℝ) ≤ (l : ℝ) / ((k : ℝ) + l) := by positivity
  calc (ramseyNumber ![k, l] : ℝ)
      ≤ Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 20) * k + 1) * ((k + l).choose l : ℝ) := hfar91
    _ ≤ Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 40) * k + 3) * ((k + l).choose l : ℝ) := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
        nlinarith [mul_nonneg hγnn hkR.le]

end CGMS

end Closer101CaseLeTenth

/-!
### `Closer_10_1`

Lean counterpart of Isabelle's `Closer_10_1` (`Closer_To_Diagonal.thy` lines 295–809): the
top-level assembly, `RN k l ≤ exp(-δk+3)·(k+l choose l)` (`δ := γ/40`, `γ := l/(k+l)`), given
`γ≤1/5`, `p0Min≤1-1/5`, and every `Big_Closer_10_1`-sourced numeric/existence fact needed, as a
pass-through parameter (mirroring the assembly `ramseyNumber_le_exp_mul_choose_far` of Theorem 9.1).
-/

section Closer101

namespace CGMS

open SimpleGraph

/-- Case 1 of `ramseyNumber_le_exp_mul_choose_closer`: the `CloserGuard` bound for `l' := l -
W.card`. -/
private theorem closer101_case1_guard (P : NoCliques.{0}) (W : Finset P.V)
    (hml : W.card < P.l) (hl4k : 4 * P.l ≤ P.k) (hk9lm : (P.k : ℝ) ≤ 9 * ((P.l : ℝ) - W.card)) :
    CloserGuard P.l P.k ≤ ((P.l - W.card : ℕ) : ℝ) := by
  have hl4kR : (4 : ℝ) * P.l ≤ P.k := by exact_mod_cast hl4k
  unfold CloserGuard
  rw [Nat.cast_sub hml.le]
  nlinarith [mul_le_mul_of_nonneg_right (min_le_right ((P.l : ℝ) / ((P.k : ℝ) + P.l)) (7 / 100))
    (Nat.cast_nonneg P.l : (0 : ℝ) ≤ P.l), hk9lm]

/-- Case 1 of `ramseyNumber_le_exp_mul_choose_closer`: transport the `hall` hypothesis to books
built on `P.restrictL U`. -/
private theorem closer101_case1_hall (basis : BookBasis) (P : NoCliques.{0}) (W U : Finset P.V)
    (hl4kP : 4 * P.l ≤ P.k)
    (hallW : ∀ B : Book.{0}, B.basis = basis → B.k = P.k → B.l = P.l - W.card →
        B.μ = (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) →
      PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)) :
    ∀ (hnoBlue : ¬ HasBlueClique
        (P.C.pullback (Function.Embedding.subtype (· ∈ U))) (P.l - W.card)) (B : Book.{0}),
        B.toNoCliques = P.restrictL U (P.l - W.card) (by omega) hnoBlue →
          B.basis = basis →
          B.μ = (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) →
        PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k) := by
  intro hnoBlue B hBP hBbasis hBμ
  exact hallW B hBbasis (by rw [hBP]; exact NoCliques.restrictL_k P)
    (by rw [hBP]; exact NoCliques.restrictL_l P) hBμ

/-- Case 2 of `ramseyNumber_le_exp_mul_choose_closer` (`W.card = maxM P.l P.k`): derive `False` via
`closer101_case2`. -/
private theorem closer101_case2_false (l k : ℕ) (hl9 : 9 ≤ l)
    (basis : BookBasis) (hnum : NumericExpOneTwentieth) (hnumlog : Book.NumericLogBound)
    (hln10 : NumericLog10)
    (P : NoCliques.{0}) (hPk : P.k = k) (hPl : P.l = l) (W U : Finset P.V)
    (hUdef : U = Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w))
    (hWgood : P.isGoodClique101 P.n W) (hWcap : W.card ≤ maxM P.l P.k)
    (hWeq : W.card = maxM P.l P.k) (hml : W.card < P.l)
    (hk9lP : (P.k : ℝ) ≤ 9 * P.l)
    (hγ15P : (P.l : ℝ) / ((P.k : ℝ) + P.l) ≤ 1 / 5)
    (hk36P : 36 ≤ P.k) (hl4kP : 4 * P.l ≤ P.k)
    (hbig101aP : Big101a P.k) (hbig101bP : Big101b P.k)
    (hnexp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k))
    (hn2exp_gt2 : ((P.k + P.l).choose P.l : ℝ) * Real.exp 2 <
      (P.n : ℝ) / 2 * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k))
    (hp0min91 : basis.p0Min ≤ 1 - (1 / 10) * (1 + 1 / 15))
    (hbook : BookSizeConditions basis P.k)
    (hbigX75 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
        BigX75 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbig53 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigRed53 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbig41 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigBlue41 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbigzz81 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigZZ81 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbigY65B : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → BigY65Bblue (l - m))
    (hbigX71 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigX71 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hnum93 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigFar93Numeric (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) k)
    (hok95b : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → 0 ≤ okFun95b basis.p0Min k +
      (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) * k / 60)
    (hall : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → ∀ B : Book.{0}, B.basis = basis →
        B.k = k → B.l = l - m →
        B.μ = (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) →
      PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)) :
    False := by
  subst hPk hPl
  have hmR : (W.card : ℝ) = (maxM P.l P.k : ℝ) := by exact_mod_cast hWeq
  have hmaxge := maxM_ge P.l P.k
  have h110 := closer101_gammaPrime_110 hk36P hml hk9lP hWcap
  have hγ'le10 := closer101_gammaPrime_le_tenth hml
    (by linarith [hmaxge, hmR] : 9 * ((P.l : ℝ) - W.card) ≤ (P.k : ℝ))
  have hCG2 := closerGuard_le_far91Guard P.l P.k W.card hml hk36P hl4kP hbig101bP h110
  -- the hypotheses at `l - m` specialise to `l - W.card - m'` via `Nat.sub_sub`
  have hgm : ∀ m', Far91Guard (P.l - W.card) P.k ≤ ((P.l - W.card - m' : ℕ) : ℝ) →
      CloserGuard P.l P.k ≤ ((P.l - (W.card + m') : ℕ) : ℝ) := fun m' hg => by
    rw [← Nat.sub_sub]; exact hCG2.trans hg
  exact P.closer101_case2 hUdef hWgood hl9 hγ15P h110 hγ'le10 hk36P hl4kP hbig101aP hbig101bP
    hln10 hnexp_gt hn2exp_gt2 basis hp0min91 hnum hnumlog
    hbook
    (fun m' hm' hg => by rw [Nat.sub_sub]; exact hbigX75 (W.card + m') (by omega) (hgm m' hg))
    (fun m' hm' hg => by rw [Nat.sub_sub]; exact hbig53 (W.card + m') (by omega) (hgm m' hg))
    (fun m' hm' hg => by rw [Nat.sub_sub]; exact hbig41 (W.card + m') (by omega) (hgm m' hg))
    (fun m' hm' hg => by rw [Nat.sub_sub]; exact hbigzz81 (W.card + m') (by omega) (hgm m' hg))
    (fun m' hm' hg => by rw [Nat.sub_sub]; exact hbigY65B (W.card + m') (by omega) (hgm m' hg))
    (fun m' hm' hg => by rw [Nat.sub_sub]; exact hbigX71 (W.card + m') (by omega) (hgm m' hg))
    (fun m' hm' hg => by rw [Nat.sub_sub]; exact hnum93 (W.card + m') (by omega) (hgm m' hg))
    (fun m' hm' hg => by rw [Nat.sub_sub]; exact hok95b (W.card + m') (by omega) (hgm m' hg))
    (fun m' hm' hg B hB hk hl hμ => hall (W.card + m') (by omega) (hgm m' hg) B hB hk
      (by rw [hl, Nat.sub_sub]) (by rw [hμ, Nat.sub_sub]))


/-- **`Closer_10_1`**: `RN k l ≤ exp(-δk+3)·(k+l choose l)` for `δ := γ/40`. Lean counterpart of
Isabelle's `Closer_To_Diagonal.thy` lines 295–809. -/
private theorem ramseyNumber_le_exp_mul_choose_closer (l k : ℕ) (hl9 : 9 ≤ l)
    (hγ15 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 5)
    (basis : BookBasis) (hp0min101 : basis.p0Min ≤ 1 - 1 / 5)
    (hnum : NumericExpOneTwentieth) (hnumlog : Book.NumericLogBound)
    (hbook : BookSizeConditions basis k)
    (hbig101a : Big101a k) (hbig101b : Big101b k) (hln10 : NumericLog10)
    (hnum15 : NumericGamfOneFifth) (hnumx320 : NumericGamfX320)
    (hbigX75 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
        BigX75 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbig53 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigRed53 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbig41 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigBlue41 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbigzz81 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigZZ81 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hbigY65B : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → BigY65Bblue (l - m))
    (hbigX71 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigX71 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m))
    (hnum93 : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigFar93Numeric (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) k)
    (hok95b : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → 0 ≤ okFun95b basis.p0Min k +
      (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) * k / 60)
    (hεAll : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      1 / 10 ≤ ((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ)) →
          (k : ℝ) / 200 ≤ okFun95b basis.p0Min k +
      (if x320 < (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) then
        (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) * k / 30
      else (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) * k / 15))
    (hall : ∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → ∀ B : Book.{0}, B.basis = basis →
        B.k = k → B.l = l - m →
        B.μ = (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) →
      PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)) :
    (ramseyNumber ![k, l] : ℝ) ≤
      Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 40) * k + 3) * ((k + l).choose l : ℝ) := by
  have hp0min91 : basis.p0Min ≤ 1 - (1 / 10) * (1 + 1 / 15) := le_trans hp0min101 (by norm_num)
  have hklR : (0 : ℝ) < (k : ℝ) + l := by positivity
  have hl4kR : (4 : ℝ) * l ≤ k := by
    rw [div_le_iff₀ hklR] at hγ15
    linarith
  have hl4k : 4 * l ≤ k := by exact_mod_cast hl4kR
  by_cases hγ10 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 10
  · exact closer101_case_le_tenth l k hl9 hγ10 basis hp0min91 hnum hnumlog
      hbook hbigX75 hbig53
      hbig41 hbigzz81 hbigY65B hbigX71 hnum93 hok95b hall
  by_contra hcon
  have hγ10gt : (1 : ℝ) / 10 < (l : ℝ) / ((k : ℝ) + l) := not_le.mp hγ10
  have hk9l : (k : ℝ) ≤ 9 * l := by
    rw [lt_div_iff₀ hklR] at hγ10gt
    linarith
  obtain ⟨hnexp_gt0, -, hn2exp_gt2_0⟩ :=
    closer101_preamble_gt_tenth l k (by omega) (by omega) hcon
  have hnlt : ramseyNumber ![k, l] - 1 < ramseyNumber ![k, l] := by
    have : k ≤ ramseyNumber ![k, l] := le_ramseyNumber_of_two_le (by omega : 2 ≤ l)
    omega
  obtain ⟨P, hPn, rfl, rfl⟩ := noCliques_of_lt_ramseyNumber (by omega : l ≤ k) hnlt
  have hnexp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k) := by
    rw [hPn]; exact hnexp_gt0
  have hn2exp_gt2 : ((P.k + P.l).choose P.l : ℝ) * Real.exp 2 <
      (P.n : ℝ) / 2 * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k) := by
    rw [hPn]; exact hn2exp_gt2_0
  have hn2exp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) / 2 * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k) :=
    lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp (by norm_num)))
      hn2exp_gt2
  obtain ⟨W, hWgood, hWcap, hWmax⟩ :=
    P.exists_max_isGoodClique101_capped (i := P.n) (maxM := maxM P.l P.k) (le_refl P.n)
  have hml : W.card < P.l := P.isGoodClique101_card_lt hWgood
  set U : Finset P.V := Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w) with hUdef
  have hcardUgt := P.closer101_cardU_gt hUdef hWgood hWcap (by omega) hl4k hbig101a hbig101b
    hln10 hγ10gt hγ15 hnexp_gt
  have hUcard1 : 1 < U.card := by
    have : (1 : ℝ) < (U.card : ℝ) := by linarith [hcardUgt, (Nat.cast_nonneg P.l : (0 : ℝ) ≤ P.l)]
    exact_mod_cast this
  rcases lt_or_eq_of_le hWcap with hWlt | hWeq
  · -- case 1: `W.card < maxM P.l P.k`, giving `γ' ≥ 1/10`
    have hmR : (W.card : ℝ) + 1 ≤ (maxM P.l P.k : ℝ) := by exact_mod_cast hWlt
    have hk9lm : (P.k : ℝ) ≤ 9 * ((P.l : ℝ) - W.card) := by
      linarith [maxM_le (l := P.l) (k := P.k) hk9l, hmR]
    have hγ'ge := closer101_gammaPrime_ge_tenth hml hk9lm
    have hg1 := closer101_case1_guard P W hml hl4k hk9lm
    have hε' := hεAll W.card hml hg1 (by
      rw [Nat.cast_sub hml.le, show (P.k : ℝ) + ((P.l : ℝ) - W.card) = ((P.k : ℝ) + P.l) - W.card
        by ring]
      exact hγ'ge)
    exact P.closer101_case1 hUdef hWgood hWmax hWlt hUcard1 hγ15 hγ'ge (by omega) hl4k hbig101a
      hln10 hnexp_gt hn2exp_gt basis hp0min101 hbook (hbigX75 W.card hml hg1)
      (hbig53 W.card hml hg1) (hbig41 W.card hml hg1) (hbigzz81 W.card hml hg1)
      (hbigY65B W.card hml hg1) (hbigX71 W.card hml hg1)
      (closer101_case1_hall basis P W U hl4k (hall W.card hml hg1)) (hnum93 W.card hml hg1)
      hε' hnum15 hnumx320
  · -- case 2: `W.card = maxM P.l P.k`, giving `1/10 - 1/k ≤ γ' ≤ 1/10`
    exact closer101_case2_false P.l P.k hl9 basis hnum hnumlog hln10 P rfl rfl W U hUdef
      hWgood hWcap hWeq hml hk9l hγ15 (by omega) hl4k hbig101a hbig101b hnexp_gt hn2exp_gt2
      hp0min91 hbook
      hbigX75 hbig53 hbig41 hbigzz81 hbigY65B hbigX71 hnum93 hok95b hall

end CGMS

end Closer101


/-!
### `ok_fun_10_1`, `Closer_10_1_unconditional`

Lean counterpart of `Closer_To_Diagonal.thy` lines 811–862: removes the `Big_Closer_10_1`-sourced
hypotheses of `ramseyNumber_le_exp_mul_choose_closer` (an unbundled list of about 20 parameters,
not a single named `Prop` as
Isabelle's `Big_Closer_10_1` is), folding them into a correction function `ok_fun_10_1 γ k` that
is `3` whenever they all hold at the relevant instance, and otherwise falls back to the trivial
bound `RN k l ≤ (k+l choose l)` (`δk` exactly cancels the fallback exponent, giving `exp 0 = 1`).
-/

section Closer101Unconditional

namespace CGMS

open SimpleGraph

/-- **`BigCloser101`**: the bundled conjunction of every hypothesis
`ramseyNumber_le_exp_mul_choose_closer` itself needs beyond `hγ15`/`basis`/`hp0min101`, at a given
`l`,`k`. It is purely a case-split device for `ok_fun_10_1`/`closer101_
unconditional`, not a reproved `∀^∞`-existence fact. -/
@[expose] def BigCloser101 (basis : BookBasis) (l k : ℕ) : Prop :=
  9 ≤ l ∧
  NumericExpOneTwentieth ∧ Book.NumericLogBound ∧
  MonoLogstir ∧ Inequality85 k ∧ BigHeightUpperBound k ∧
  16 ≤ k ∧ Big39 k ∧ Big42a k ∧ Big42b k ∧
  (1 + eps k) ^ 2 * eps k ^ ((1 : ℝ) / 2) ≤ 1 ∧
  (1 + eps k) ^ (2 * eps k ^ ((-1 : ℝ) / 2)) ≤ 2 ∧
  eps k ^ ((1 : ℝ) / 2) ≤ 1 / 3 ∧
  2 * eps k ^ ((1 : ℝ) / 2) < basis.p0Min ∧
  Big101a k ∧ Big101b k ∧ NumericLog10 ∧
  NumericGamfOneFifth ∧ NumericGamfX320 ∧
  (∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigX75 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m)) ∧
  (∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigRed53 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m)) ∧
  (∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigBlue41 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m)) ∧
  (∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigZZ81 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m)) ∧
  (∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → BigY65Bblue (l - m)) ∧
  (∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigX71 (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) (l - m)) ∧
  (∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
      BigFar93Numeric (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) k) ∧
  (∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → 0 ≤ okFun95b basis.p0Min k +
    (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) * k / 60) ∧
  (∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) →
    1 / 10 ≤ ((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ)) →
        (k : ℝ) / 200 ≤ okFun95b basis.p0Min k +
    (if x320 < (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) then
      (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) * k / 30
    else (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) * k / 15)) ∧
  (∀ m, m < l → CloserGuard l k ≤ ((l - m : ℕ) : ℝ) → ∀ B : Book.{0}, B.basis = basis → B.k = k →
      B.l = l - m →
      B.μ = (((l - m : ℕ) : ℝ) / ((k : ℝ) + ((l - m : ℕ) : ℝ))) →
    PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k))

open Classical in
/-- **`ok_fun_10_1`**: `3` if `BigCloser101` holds at the corresponding
`l := ⌈(γ/(1-γ))·k⌉` instance, else the trivial fallback `γ/40·k`. Lean
counterpart of Isabelle's `ok_fun_10_1` (`Closer_To_Diagonal.thy` line
811). -/
@[expose] noncomputable def okFun101 (basis : BookBasis) (γ : ℝ) (k : ℕ) : ℝ :=
  if BigCloser101 basis (Nat.ceil ((γ / (1 - γ)) * k)) k then 3 else γ / 40 * k

/-- **`Closer_10_1_unconditional`**. Lean counterpart of Isabelle's
`Closer_To_Diagonal.thy` lines 836–862. -/
theorem closer101_unconditional (l k : ℕ) (basis : BookBasis)
    (hγpos : 0 < (l : ℝ) / ((k : ℝ) + l)) (hγ15 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 5)
    (hp0min101 : basis.p0Min ≤ 1 - 1 / 5) :
    (ramseyNumber ![k, l] : ℝ) ≤
      Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 40) * k +
        okFun101 basis ((l : ℝ) / ((k : ℝ) + l)) k) * ((k + l).choose l : ℝ) := by
  have hlpos : 0 < l := Nat.pos_of_ne_zero fun h => by simp [h] at hγpos
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hlpos
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h => by
    subst h
    norm_num [div_self hlR.ne'] at hγ15
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hklR : (0 : ℝ) < (k : ℝ) + l := by linarith
  set γ : ℝ := (l : ℝ) / ((k : ℝ) + l) with hγdef
  have hval : (γ / (1 - γ)) * (k : ℝ) = (l : ℝ) := by
    have h1mγ : (1 : ℝ) - γ = (k : ℝ) / ((k : ℝ) + l) := by
      rw [hγdef]; field_simp; ring
    rw [h1mγ, hγdef]
    field_simp
  have hceil_eq : Nat.ceil ((γ / (1 - γ)) * (k : ℝ)) = l := by
    rw [hval]; exact Nat.ceil_natCast l
  unfold okFun101
  rw [hceil_eq]
  by_cases hbig : BigCloser101 basis l k
  · rw [ite_eq_left hbig]
    obtain ⟨hl9, hnum, hnumlog, mono, ineq85, hub, hk16, big39, big42a, big42b, bigY62_1,
      bigY62_2, big13, hp0Min, hbig101a, hbig101b, hln10, hnum15, hnumx320, hbigX75, hbig53,
      hbig41, hbigzz81, hbigY65B, hbigX71, hnum93, hok95b, hεAll, hall⟩ := hbig
    exact ramseyNumber_le_exp_mul_choose_closer l k hl9 hγ15 basis hp0min101 hnum hnumlog
      { mono, ineq85, hub, hk16, big39, big42a, big42b, bigY62_1, bigY62_2, big13, hp0Min }
      hbig101a hbig101b hln10 hnum15 hnumx320 hbigX75
      hbig53 hbig41 hbigzz81 hbigY65B hbigX71 hnum93 hok95b hεAll hall
  · rw [ite_eq_right hbig]
    have heq0 : -(γ / 40) * (k : ℝ) + γ / 40 * (k : ℝ) = 0 := by ring
    rw [heq0, Real.exp_zero, one_mul]
    have hRNle := ramseyNumber_le_add_choose k l hkpos hlpos
    exact_mod_cast hRNle

end CGMS

end Closer101Unconditional
