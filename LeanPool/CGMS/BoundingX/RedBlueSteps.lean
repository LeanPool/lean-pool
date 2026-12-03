/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.BoundingY.StepBounds
import LeanPool.CGMS.BigBlueSteps.StepLimit
import LeanPool.CGMS.Ramsey.Bounds
import LeanPool.CGMS.RedSteps.Lemma
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Lemma

/-!
# Bounding the size of `X`: Lemmas 7.1 to 7.5 (preliminaries)

This file contains the first part of the estimates on the size of `Xseq i` along the step sequence
of a book `B`. Lemma 7.2 bounds the product of the ratios `card (Xseq (i+1)) / card (Xseq i)` over
the red steps `i`, and Lemma 7.3 does the same for the big-blue steps, in terms of the number of
density-boost steps. The proofs use the sets `Bdelta i` of vertices added to the book `Bseq` at
step `i`, whose cardinalities telescope. The file also defines the sets `dboostStar` of
"moderate" density-boost steps and the aggregate `bigbeta` of the corresponding `beta` values, and
proves the telescoping identities `sum_odds_even` and `sum_odds_odd` together with the two height
estimates `X_26` and `X_28` needed for Lemma 7.5.

This file translates part of the Isabelle theory `Bounding_X.thy` (lines 9–540) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.prod_card_xSeq_ratio_redSteps_ge`: Lemma 7.2, the product bound over red steps.
* `CGMS.Book.prod_card_xSeq_ratio_bblueSteps_ge`: Lemma 7.3, the product bound over big-blue steps.
* `CGMS.Book.bDelta`, `CGMS.Book.card_bSeq_sum`: the vertices added to `Bseq` at each step, and
  the telescoping identity for `card (Bseq i)`.
* `CGMS.Book.sum_hgt_diff_odd_le`, `CGMS.Book.le_sum_hgt_diff_bblueSteps`: the two height estimates
  behind Lemma 7.5.
* `CGMS.Book.dboostStar`, `CGMS.Book.bigbeta`: the moderate density-boost steps and the
  aggregate `beta`.
* `CGMS.Book.bigbeta_ge_square`: the lower bound `bigbeta ≥ 1/k²`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `xseq_eq_filter_of_redStep`

Lean counterpart of the `next_state`-unfolding step Isabelle performs inline inside `X_7_2`'s
proof (`Bounding_X.thy` lines 223–225): at a red step `i`, `Xseq (i+1)` is exactly the central
vertex's red-neighbourhood within `Xseq i`. This mirrors the `hXsucc` derivation in
`pseq_succ_ge_of_redStep`,
extracted here as a standalone fact since `X_7_2` needs it without the rest of `Y_6_4_Red`'s
density argument.
-/

section XseqRedTransition

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **At a red step `i`, `Xseq (i+1) = (Xseq i).filter (Red.Adj (cvx
i))`.** Lean counterpart of the `next_state`-unfolding Isabelle performs
inline inside `X_7_2`'s proof (`Bounding_X.thy` lines 223–225). -/
theorem xseq_eq_filter_of_redStep {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep}) :
    B.xSeq (i + 1) = (B.xSeq i).filter (B.Red.Adj (B.cvx i)) := by
  obtain ⟨hnt, hodd, hmb, hred⟩ := (B.stepperKind_eq_redStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .redStep i).mp hi)
  set X := B.xSeq i with hXdef
  set Y := B.ySeq i with hYdef
  set x := B.cvx i with hxdef
  have hxeq : x = B.chooseCentralVx X Y := by rw [hxdef, hXdef, hYdef]; rfl
  have hred' : B.Reddish X Y (genDensity B.Red X Y) x := by rw [hxeq]; exact hred
  change (B.stepper (i + 1)).1 = X.filter (B.Red.Adj x)
  conv_lhs => unfold stepper
  dsimp only
  split_ifs with hterm'
  · exact absurd hterm' hnt
  · unfold nextState
    dsimp only
    split_ifs with hmb' hred''
    · exact absurd hmb' hmb
    · rfl
    · exact absurd hred' hred''

end Book

end CGMS

end XseqRedTransition

/-!
### `Big_X_7_2`, `ok_fun_72`, `X_7_2`'s pointwise bound

Lean counterpart of `Bounding_X.thy` lines 163–180 and the first `have *` block of `X_7_2`'s proof
(lines 219–233), part of Lemma 7.2. `BigX72` and `okFun72` are the size-threshold predicate and
the `o(k)`-correction function. Here they are hypotheses;
Isabelle's `Big_X_7_2` and `ok_fun_72` (that they hold eventually) are `CGMS.eventually_x72` in
`CGMS/Main/SizeConditions.lean`.
-/

section X72Pointwise

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Big_X_7_2 μ l`**: the size threshold `X_7_2` needs. Lean
counterpart of Isabelle's `Big_X_7_2` (`Bounding_X.thy` lines 165–166).
-/
@[expose] def BigX72 (μ : ℝ) (l : ℕ) : Prop :=
  3 ≤ ⌈(l : ℝ) ^ ((3 : ℝ) / 4)⌉₊ ∧ 1 / (1 - μ) < l

/-- **`ok_fun_72 μ k`**: the `o(k)` correction term in `X_7_2`'s
asymptotic bound. Lean counterpart of Isabelle's `ok_fun_72`
(`Bounding_X.thy` line 177). -/
@[expose] noncomputable def okFun72 (μ : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) / Real.log 2) * Real.log (1 - 1 / (k * (1 - μ)))

/-- **`k·(1-μ) > 1`**: the multiplicative restatement of `Big_X_7_2`'s `k > 1/(1-μ)` conjunct
(combined with `l ≤ k`). A shared building block for `ramseyNumber_X72_gt_k`,
`one_sub_mu_gt_inv_R`, and the final assembly of `prod_card_xSeq_ratio_redSteps_ge`. -/
theorem k_mul_one_sub_mu_gt_one (big : BigX72 B.μ B.l) : (1 : ℝ) < B.k * (1 - B.μ) := by
  have hmuk : 1 / (1 - B.μ) < (B.k : ℝ) := by
    have hlk : (B.l : ℝ) ≤ B.k := by exact_mod_cast B.l_le_k
    exact lt_of_lt_of_le big.2 hlk
  have h1 : (0 : ℝ) < 1 - B.μ := by linarith [B.mu_lt_one]
  rwa [div_lt_iff₀ h1] at hmuk

/-- **`R > k`**, where `R := ramseyNumber ![k, m]` with `m` the `X_7_2`-
scoped Ramsey-number threshold. Lean counterpart of the first `obtain`
inside Isabelle's `X_7_2` (`Bounding_X.thy` lines 216–219), via the
already-proved `mul_lt_ramseyNumber` product lower bound rather than
Isabelle's `RN_gt1`. -/
theorem ramseyNumber_X72_gt_k (big : BigX72 B.μ B.l) :
    B.k < ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] := by
  set m := ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊ with hmdef
  have hm3 : 3 ≤ m := big.1
  have hkpos : 0 < B.k := B.toNoCliques.k_pos
  have hmpos : 0 < m := by omega
  have hmul := mul_lt_ramseyNumber hkpos hmpos
  have hk2 : 2 ≤ B.k := by
    have h2 := B.k_mul_one_sub_mu_gt_one big
    have h3 : (1 : ℝ) < B.k := by nlinarith [B.mu_pos, B.mu_lt_one]
    exact_mod_cast (by exact_mod_cast h3 : (1 : ℕ) < B.k)
  have : B.k ≤ (B.k - 1) * (m - 1) := by
    have hm1 : 2 ≤ m - 1 := by omega
    have hk1 : 1 ≤ B.k - 1 := by omega
    nlinarith [Nat.sub_add_cancel (show 1 ≤ B.k by omega)]
  omega

/-- **`1-μ > 1/R`**, where `R := ramseyNumber ![k, m]`. Lean counterpart of
Isabelle's `bigR` (`Bounding_X.thy` lines 219–220). -/
theorem one_sub_mu_gt_inv_R (big : BigX72 B.μ B.l) :
    1 - B.μ > 1 / (ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ) := by
  set R := ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] with hRdef
  have hRk := B.ramseyNumber_X72_gt_k big
  have hkpos : 0 < B.k := B.toNoCliques.k_pos
  have hkR : (B.k : ℝ) < (R : ℝ) := by exact_mod_cast hRk
  have hkposR : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast hkpos
  have h1muk : 1 / (1 - B.μ) < (B.k : ℝ) := by
    have hlk : (B.l : ℝ) ≤ B.k := by exact_mod_cast B.l_le_k
    exact lt_of_lt_of_le big.2 hlk
  have h1mu : (0 : ℝ) < 1 - B.μ := by linarith [B.mu_lt_one]
  have hinvk : 1 - B.μ > 1 / (B.k : ℝ) := by
    rw [gt_iff_lt, div_lt_iff₀ hkposR]
    have := (div_lt_iff₀ h1mu).mp h1muk
    linarith [this]
  have hinvR : 1 / (R : ℝ) < 1 / (B.k : ℝ) :=
    one_div_lt_one_div_of_lt hkposR hkR
  linarith [hinvk, hinvR]

/-- **`X_7_2`'s pointwise bound**: at a red step `i`, `1-μ-1/R ≤
card(Xseq(i+1))/card(Xseq i)`. Lean counterpart of Isabelle's `have *`
inside `X_7_2`'s proof (`Bounding_X.thy` lines 221–233). -/
theorem x_7_2_pointwise {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep})
    (big : BigX72 B.μ B.l) :
    1 - B.μ - 1 / (ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ) ≤
      ((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card := by
  set R := ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] with hRdef
  have hnextX := B.xseq_eq_filter_of_redStep hi
  have hiRD : i ∈ B.StepClass {StepKind.redStep, .dboostStep} :=
    B.mem_stepClass_iff.mpr (Or.inl (B.mem_stepClass_iff.mp hi))
  obtain ⟨hnt, -⟩ := B.not_term_not_manyBluish_of_red_dboost hiRD
  rw [TerminationCondition, not_or, not_le] at hnt
  have hcardX : R < (B.xSeq i).card := hnt.1
  have h1 : (1 - B.μ) * (B.xSeq i).card - 1 ≤
      (((B.xSeq i).filter (B.Red.Adj (B.cvx i))).card : ℝ) :=
    (B.card_cvx_Neighbours hiRD).2
  have hRpos : (0 : ℝ) < (R : ℝ) := by
    have hRk := B.ramseyNumber_X72_gt_k big
    rw [← hRdef] at hRk
    have hkpos : 0 < B.k := B.toNoCliques.k_pos
    have : 0 < R := lt_of_le_of_lt (Nat.zero_le B.k) hRk
    exact_mod_cast this
  have hXpos : (0 : ℝ) < ((B.xSeq i).card : ℝ) := by
    have : 0 < (B.xSeq i).card := lt_of_le_of_lt (Nat.zero_le _) hcardX
    exact_mod_cast this
  have hXR : (R:ℝ) < ((B.xSeq i).card : ℝ) := by exact_mod_cast hcardX
  have hstep1 : 1 - B.μ - 1 / (R:ℝ) ≤ 1 - B.μ - 1 / ((B.xSeq i).card : ℝ) := by
    have := one_div_lt_one_div_of_lt hRpos hXR
    linarith
  have hstep2 : 1 - B.μ - 1 / ((B.xSeq i).card : ℝ) ≤
      (((B.xSeq i).filter (B.Red.Adj (B.cvx i))).card : ℝ) / (B.xSeq i).card := by
    rw [le_div_iff₀ hXpos]
    have hcancel : (1 / ((B.xSeq i).card : ℝ)) * (B.xSeq i).card = 1 := by
      field_simp
    nlinarith [h1, hcancel]
  rw [hnextX]
  linarith [hstep1, hstep2]

end Book

end CGMS

end X72Pointwise

/-!
### `X_7_2`'s finite-product induction

Lean counterpart of the finite-induction block inside Isabelle's `X_7_2` (`Bounding_X.thy`
lines 235–252): `(1-μ-1/R)^card R ≤ ∏i∈R, card(Xseq(i+1))/card(Xseq i)`, via
`Finset.prod_le_prod₀` applied against the constant function `fun _ => 1-μ-1/R` rather than
Isabelle's explicit `Finset.induct` (`Finset.prod_const` collapses the constant product to a power
directly, avoiding the induction Isabelle spells out by hand).
-/

section X72Telescope

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`X_7_2`'s finite-product induction**: `(1-μ-1/R)^card(REDS
haltedPoint) ≤ ∏i∈REDS haltedPoint, card(Xseq(i+1))/card(Xseq i)`. Lean
counterpart of Isabelle's induction (`Bounding_X.thy` lines 235–252). -/
theorem x_7_2_telescope (big : BigX72 B.μ B.l) :
    (1 - B.μ - 1 / (ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ)) ^
        (B.redSteps B.haltedPoint).card ≤
      ∏ i ∈ B.redSteps B.haltedPoint, ((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card := by
  have hpoint : ∀ i ∈ B.redSteps B.haltedPoint,
      1 - B.μ - 1 / (ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ) ≤
        ((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card := by
    intro i hi
    have hiR : i ∈ B.StepClass {StepKind.redStep} := by
      rw [B.stepClass_redStep_eq]; exact hi
    exact B.x_7_2_pointwise hiR big
  have hcnn : (0 : ℝ) ≤ 1 - B.μ - 1 / (ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ) := by
    have hbig := B.one_sub_mu_gt_inv_R big
    linarith
  have h := Finset.prod_le_prod₀ (s := B.redSteps B.haltedPoint)
    (f := fun _ : ℕ => 1 - B.μ - 1 / (ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ))
    (g := fun i => ((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card)
    (fun _ _ => hcnn) hpoint
  rwa [Finset.prod_const] at h

end Book

end CGMS

end X72Telescope

/-!
### `X_7_2`

Lean counterpart of Isabelle's `X_7_2` (`Bounding_X.thy` lines 210–298), Lemma 7.2:
`2 powr ok_fun_72 μ k * (1-μ) ^ card R ≤ ∏i∈R, card(xSeq(i+1))/card(xSeq i)`, where
`R := Step_class {red_step}`. This combines the finite-product bound of `x_7_2_telescope` with the
asymptotic `ln`/`rpow` chain (`Bounding_X.thy` lines 253–298) turning `ok_fun_72`'s definition
into the stated `2 powr _` factor.
-/

section X72

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`X_7_2`**: `2 ^ ok_fun_72 μ k * (1-μ) ^ card(Step_class {red_step}) ≤
∏i∈Step_class{red_step}, card(Xseq(i+1))/card(Xseq i)`. Lean counterpart of Isabelle's `X_7_2`
(`Bounding_X.thy` lines 210–298), Lemma 7.2. -/
theorem prod_card_xSeq_ratio_redSteps_ge (big : BigX72 B.μ B.l) :
    (2 : ℝ) ^ (okFun72 B.μ B.k) * (1 - B.μ) ^ (B.redSteps B.haltedPoint).card ≤
      ∏ i ∈ B.redSteps B.haltedPoint, ((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card := by
  set R := ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] with hRdef
  set t := (B.redSteps B.haltedPoint).card with htdef
  have hk1mu := B.k_mul_one_sub_mu_gt_one big
  have h1mu : (0 : ℝ) < 1 - B.μ := by linarith [B.mu_lt_one]
  have hkposR : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hRk := B.ramseyNumber_X72_gt_k big
  rw [← hRdef] at hRk
  have hkR : (B.k : ℝ) < (R : ℝ) := by exact_mod_cast hRk
  have hbigR := B.one_sub_mu_gt_inv_R big
  rw [← hRdef] at hbigR
  -- `a := 1-μ-1/k > 0` and `b := 1-μ-1/R > 0`, `a ≤ b`.
  have hAk_pos : (0 : ℝ) < 1 - B.μ - 1 / (B.k : ℝ) := by
    have : 1 / (B.k : ℝ) < 1 - B.μ := by
      rw [div_lt_iff₀ hkposR]
      nlinarith [hk1mu]
    linarith
  have hAR_pos : (0 : ℝ) < 1 - B.μ - 1 / (R : ℝ) := by linarith [hbigR]
  have hln_le : Real.log (1 - B.μ - 1 / (B.k : ℝ)) ≤ Real.log (1 - B.μ - 1 / (R : ℝ)) :=
    (Real.log_le_log_iff hAk_pos hAR_pos).mpr
      (by linarith [one_div_le_one_div_of_le hkposR hkR.le])
  -- `ok_fun_72 μ k * ln 2 = k * ln(1 - 1/(k*(1-μ)))` and `1 - 1/(k*(1-μ)) = a/(1-μ)`.
  have hokdef : okFun72 B.μ B.k * Real.log 2 =
      (B.k : ℝ) * Real.log (1 - 1 / ((B.k : ℝ) * (1 - B.μ))) := by
    unfold okFun72
    rw [mul_right_comm, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  have hlogeq : Real.log (1 - 1 / ((B.k : ℝ) * (1 - B.μ))) =
      Real.log (1 - B.μ - 1 / (B.k : ℝ)) - Real.log (1 - B.μ) := by
    have hkne : (B.k : ℝ) ≠ 0 := hkposR.ne'
    have hmune : (1 - B.μ : ℝ) ≠ 0 := h1mu.ne'
    rw [← Real.log_div hAk_pos.ne' hmune]
    congr 1
    field_simp
  have hln_nonpos : Real.log (1 - 1 / ((B.k : ℝ) * (1 - B.μ))) ≤ 0 := by
    apply Real.log_nonpos
    · rw [sub_nonneg, div_le_one (mul_pos hkposR h1mu)]
      linarith [hk1mu]
    · have : (0 : ℝ) ≤ 1 / ((B.k : ℝ) * (1 - B.μ)) := by positivity
      linarith
  have htk : (t : ℝ) ≤ (B.k : ℝ) := by
    have h := B.red_step_limit
    rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
    exact_mod_cast h.le
  -- `ok_fun_72 μ k * ln 2 + t·ln(1-μ) ≤ t·ln b`.
  have hchain : okFun72 B.μ B.k * Real.log 2 + (t : ℝ) * Real.log (1 - B.μ) ≤
      (t : ℝ) * Real.log (1 - B.μ - 1 / (R : ℝ)) := by
    have h1 := mul_le_mul_of_nonpos_right htk hln_nonpos
    have h2 := mul_le_mul_of_nonneg_left hln_le (Nat.cast_nonneg t)
    rw [hokdef]
    rw [hlogeq] at h1 ⊢
    rw [mul_sub] at h1
    linarith
  -- Exponentiate: `2 ^ ok_fun_72 μ k * (1-μ)^t ≤ (1-μ-1/R)^t`.
  have hfinal : (2 : ℝ) ^ (okFun72 B.μ B.k) * (1 - B.μ) ^ t ≤ (1 - B.μ - 1 / (R : ℝ)) ^ t := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num), Real.log_pow,
      Real.log_pow]
    exact hchain
  exact hfinal.trans (B.x_7_2_telescope big)

end Book

end CGMS

end X72

/-!
### `Bdelta`, `card_bDelta`, `card_bSeq_mono`, `card_bSeq_sum`

Lean counterpart of `Bounding_X.thy` lines 300–320, the preliminaries of Lemma 7.3: `Bdelta i`, the
vertex(es) added to `Bseq` at step `i`, and the telescoping identity
`card(Bseq i) = ∑j<i, card(Bdelta j)`. Isabelle's `Bdelta` takes an unused `μ` parameter (a
currying artifact of its definition inside a `μ`-parametrised context); here it is dropped, since
`B.μ` is already part of the ambient `Book` structure.
-/

section bDelta

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Bdelta i`**: the vertices added to `Bseq` at step `i`. Lean
counterpart of Isabelle's `Bdelta` (`Bounding_X.thy` line 303). -/
noncomputable def bDelta (i : ℕ) : Finset B.V := B.bSeq (i + 1) \ B.bSeq i

/-- **`card(Bdelta i) = card(Bseq(i+1)) - card(Bseq i)`.** Lean
counterpart of Isabelle's `card_bDelta` (`Bounding_X.thy` lines
305–306). -/
private theorem card_bDelta (i : ℕ) :
    (B.bDelta i).card = (B.bSeq (i + 1)).card - (B.bSeq i).card := by
  unfold bDelta
  exact Finset.card_sdiff_of_subset (B.bSeq_subset_succ i)

/-- **`Bseq` is card-monotone.** Lean counterpart of Isabelle's
`card_bSeq_mono` (`Bounding_X.thy` lines 308–309). -/
theorem card_bSeq_mono (i : ℕ) : (B.bSeq i).card ≤ (B.bSeq (i + 1)).card :=
  Finset.card_le_card (B.bSeq_subset_succ i)

/-- **The telescoping identity**: `card(Bseq i) = ∑j<i, card(Bdelta
j)`. Lean counterpart of Isabelle's `card_Bseq_sum` (`Bounding_X.thy`
lines 311–320). -/
theorem card_bSeq_sum (i : ℕ) :
    (B.bSeq i).card = ∑ j ∈ Finset.range i, (B.bDelta j).card := by
  induction i with
  | zero =>
    have hB0 : B.bSeq 0 = (∅ : Finset B.V) := rfl
    simp [hB0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, card_bDelta]
    have := B.card_bSeq_mono n
    omega

end Book

end CGMS

end bDelta

/-!
### `bDelta_bblue_step`, `bDelta_dboost_step`, `card_bDelta_dboost_step`, `bDelta_trivial_step`

Lean counterpart of `Bounding_X.thy` lines 322–378: `Bdelta i`'s value at each of the four step
kinds, namely the chosen blue book's `S` at a big-blue step, the singleton central vertex at a
density-boost step, and `∅` at a red, degree-regularisation or halted step.
-/

section BdeltaSteps

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **At a big-blue step `i`, `Bdelta i` is the chosen blue book's `S`,
a subset of `Xseq i`, with `μ^|S|·|Xseq i|/2 ≤ card(Xseq(i+1))`.** Lean
counterpart of Isabelle's `bDelta_bblue_step` (`Bounding_X.thy` lines
326–349). -/
theorem bDelta_bblue_step {i : ℕ} (hi : i ∈ B.StepClass {StepKind.bblueStep}) :
    ∃ S ⊆ B.xSeq i, B.bDelta i = S ∧
      B.μ ^ S.card * (B.xSeq i).card / 2 ≤ ((B.xSeq (i + 1)).card : ℝ) := by
  classical
  obtain ⟨hnt, hodd, hmb⟩ := (B.stepperKind_eq_bblueStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .bblueStep i).mp hi)
  set X := B.xSeq i with hXdef
  have hXsucc : B.xSeq (i + 1) = (B.chooseBlueBook X).2 := by
    change (B.stepper (i + 1)).1 = (B.chooseBlueBook X).2
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · have hmbraw : B.manyBluish (B.stepper i).1 := hmb
      unfold nextState
      dsimp only
      rw [ite_eq_left hmbraw]
      rfl
  have hBsucc : B.bSeq (i + 1) = B.bSeq i ∪ (B.chooseBlueBook X).1 := by
    change (B.stepper (i + 1)).2.2.2 = (B.stepper i).2.2.2 ∪ (B.chooseBlueBook X).1
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · have hmbraw : B.manyBluish (B.stepper i).1 := hmb
      unfold nextState
      dsimp only
      rw [ite_eq_left hmbraw]
      rfl
  have hgood := (B.chooseBlueBook_spec X).1
  have hSsub : (B.chooseBlueBook X).1 ⊆ X := (B.chooseBlueBook_subset X).1
  have hvalid := B.validState_stepper i
  have hdisjXB : Disjoint X (B.bSeq i) := hvalid.1.2.2.1
  have hdisjSB : Disjoint (B.chooseBlueBook X).1 (B.bSeq i) := hdisjXB.mono_left hSsub
  refine ⟨(B.chooseBlueBook X).1, hSsub, ?_, ?_⟩
  · unfold bDelta
    rw [hBsucc]
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hyBS, hynotB⟩
      rcases hyBS with hyB | hyS
      · exact absurd hyB hynotB
      · exact hyS
    · intro hyS
      exact ⟨Or.inr hyS, fun hyB => Finset.disjoint_left.mp hdisjSB hyS hyB⟩
  · rw [hXsucc]
    exact hgood.2.2.2

/-- **At a density-boost step `i`, `Bdelta i = {cvx i}`.** Lean
counterpart of Isabelle's `bDelta_dboost_step` (`Bounding_X.thy` lines
351–364). -/
theorem bDelta_dboost_step {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dboostStep}) :
    ∃ x ∈ B.xSeq i, B.bDelta i = {x} := by
  obtain ⟨hnt, hodd, hmb, hred⟩ := (B.stepperKind_eq_dboostStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .dboostStep i).mp hi)
  have hcvxX : B.cvx i ∈ B.xSeq i := B.chooseCentralVx_mem hnt hmb
  refine ⟨B.cvx i, hcvxX, ?_⟩
  have hBsucc : B.bSeq (i + 1) = insert (B.cvx i) (B.bSeq i) := by
    change (B.stepper (i + 1)).2.2.2 = insert (B.cvx i) (B.stepper i).2.2.2
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · unfold nextState
      dsimp only
      split_ifs with hmb' hred' <;>
        first
          | rfl
          | exact absurd hmb' hmb
          | exact absurd hred' hred
  have hvalid := B.validState_stepper i
  have hdisjXB : Disjoint (B.xSeq i) (B.bSeq i) := hvalid.1.2.2.1
  have hcvxnotB : B.cvx i ∉ B.bSeq i := Finset.disjoint_left.mp hdisjXB hcvxX
  unfold bDelta
  rw [hBsucc, Finset.insert_sdiff_of_notMem _ hcvxnotB, Finset.sdiff_self]
  rfl

/-- **`card(Bdelta i) = 1`, at a density-boost step.** Lean counterpart
of Isabelle's `card_bDelta_dboost_step` (`Bounding_X.thy` lines
366–368). -/
theorem card_bDelta_dboost_step {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dboostStep}) :
    (B.bDelta i).card = 1 := by
  obtain ⟨x, -, hx⟩ := B.bDelta_dboost_step hi
  rw [hx, Finset.card_singleton]

/-- **`Bdelta i = ∅`, at a red, degree-regularisation, or halted step.**
Lean counterpart of Isabelle's `bDelta_trivial_step` (`Bounding_X.thy`
lines 370–373). -/
theorem bDelta_trivial_step {i : ℕ}
    (hi : i ∈ B.StepClass {StepKind.redStep, .dregStep, .halted}) :
    B.bDelta i = ∅ := by
  have hBseq_eq : B.bSeq (i + 1) = B.bSeq i := by
    change (B.stepper (i + 1)).2.2.2 = (B.stepper i).2.2.2
    rcases B.mem_stepClass_iff.mp hi with hred | hdreg | hhalted
    · obtain ⟨hnt, hodd, hmb, hred⟩ := (B.stepperKind_eq_redStep_iff i).mp hred
      conv_lhs => unfold stepper
      dsimp only
      split_ifs with hterm'
      · exact absurd hterm' hnt
      · unfold nextState
        dsimp only
        split_ifs with hmb' hred' <;>
          first
            | rfl
            | exact absurd hmb' hmb
            | exact absurd hred hred'
    · obtain ⟨hnt, heven⟩ := (B.stepperKind_eq_dregStep_iff i).mp hdreg
      conv_lhs => unfold stepper
      dsimp only
      split_ifs with hterm'
      · exact absurd hterm' hnt
      · unfold degreeReg
        rfl
    · have hntc : B.TerminationCondition (B.stepper i).1 (B.stepper i).2.1 :=
        (B.stepperKind_eq_halted_iff i).mp hhalted
      conv_lhs => unfold stepper
      dsimp only
      rw [ite_eq_left hntc]
  unfold bDelta
  rw [hBseq_eq, Finset.sdiff_self]

end Book

end CGMS

end BdeltaSteps

/-!
### `ok_fun_73`

Lean counterpart of Isabelle's `ok_fun_73` (`Bounding_X.thy` line 380): the `o(k)` correction term
in `X_7_3`'s asymptotic bound. Isabelle's `ok_fun_73 ∈ o(real)` is not
stated separately; the bound the proof needs is `CGMS.eventually_hok111`
(`CGMS/Main/Numerics.lean`).
-/

section OkFun73

namespace CGMS

/-- **`ok_fun_73 k`**: the `o(k)` correction term in `X_7_3`'s
asymptotic bound. Lean counterpart of Isabelle's `ok_fun_73`
(`Bounding_X.thy` line 380). -/
@[expose] noncomputable def okFun73 (k : ℕ) : ℝ := -((k : ℝ) ^ ((3 : ℝ) / 4))

end CGMS

end OkFun73

/-!
### `X_7_3`

Lean counterpart of Isabelle's `X_7_3` (`Bounding_X.thy` lines 386–428), Lemma 7.3:
`2 powr ok_fun_73 k * μ ^ (l - card(Step_class{dboost_step})) ≤
∏i∈Step_class{bblue_step}, card(Xseq(i+1))/card(Xseq i)`. Route: construct an index `i` strictly
past every big-blue/density-boost step, split `card(Bseq i)`'s telescoping sum (`card_bSeq_sum`)
into its big-blue, density-boost and "trivial" parts, bound `card(Bseq i) < l` (`cardBs_lt_l`) to
get `∑_{bblue} card(bDelta j) ≤ l - card(Step_class{dboost_step})`, then chain through
`bDelta_bblue_step`'s pointwise bound via `Finset.prod_le_prod₀`.
-/

section X73

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Step_class {bblue_step}` is finite.** A subset of the finite
`Step_class {bblue_step,dboost_step}`. -/
theorem stepClass_bblueStep_finite : (B.StepClass {StepKind.bblueStep}).Finite :=
  B.stepClass_bblueDboost_finite.subset
    (fun _ h => B.mem_stepClass_iff.mpr (Or.inl (B.mem_stepClass_iff.mp h)))

/-- **`Step_class {dboost_step}` is finite.** A subset of the finite
`Step_class {bblue_step,dboost_step}`. -/
theorem stepClass_dboostStep_finite : (B.StepClass {StepKind.dboostStep}).Finite :=
  B.stepClass_bblueDboost_finite.subset
    (fun _ h => B.mem_stepClass_iff.mpr (Or.inr (B.mem_stepClass_iff.mp h)))

/-- The number of big-blue steps is at most `k ^ (3/4)`. -/
private lemma card_bblue_le_k (big : BigBlue41 B.μ B.l) :
    (B.stepClass_bblueStep_finite.toFinset.card : ℝ) ≤ (B.k : ℝ) ^ ((3 : ℝ) / 4) := by
  have h := B.bblue_step_limit big
  rw [Set.ncard_eq_toFinset_card _ B.stepClass_bblueStep_finite] at h
  exact h.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast B.l_le_k) (by norm_num))

/-- **`X_7_3`**: `2 ^ ok_fun_73 k * μ ^ (l - card(Step_class{dboost_step})) ≤
∏i∈Step_class{bblue_step}, card(Xseq(i+1))/card(Xseq i)`. Lean counterpart of Isabelle's `X_7_3`
(`Bounding_X.thy` lines 386–428), Lemma 7.3. -/
theorem prod_card_xSeq_ratio_bblueSteps_ge (big : BigBlue41 B.μ B.l) :
    (2 : ℝ) ^ (okFun73 B.k) * B.μ ^ (B.l - B.stepClass_dboostStep_finite.toFinset.card) ≤
      ∏ i ∈ B.stepClass_bblueStep_finite.toFinset,
        ((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card := by
  classical
  set Bfs := B.stepClass_bblueStep_finite.toFinset with hBfsdef
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  have hBmem : ∀ j, j ∈ Bfs ↔ B.stepperKind j = .bblueStep := fun j => by
    rw [hBfsdef, Set.Finite.mem_toFinset, mem_stepClass_iff, Set.mem_singleton_iff]
  have hSmem : ∀ j, j ∈ Sfs ↔ B.stepperKind j = .dboostStep := fun j => by
    rw [hSfsdef, Set.Finite.mem_toFinset, mem_stepClass_iff, Set.mem_singleton_iff]
  have hdisjBS : Disjoint Bfs Sfs := Finset.disjoint_left.mpr fun j hjB hjS => by
    rw [hBmem] at hjB
    rw [hSmem, hjB] at hjS
    exact absurd hjS (by decide)
  -- An index strictly past every element of `Bfs ∪ Sfs`.
  set i := (Bfs ∪ Sfs).sup id + 1 with hidef
  have hBSsub : Bfs ∪ Sfs ⊆ Finset.range i := fun j hj => Finset.mem_range.mpr <| by
    have := Finset.le_sup (f := id) hj
    simp only [id] at this
    omega
  -- All other steps have `Bdelta = ∅`.
  have hrest : ∑ j ∈ Bfs ∪ Sfs, (B.bDelta j).card = ∑ j ∈ Finset.range i, (B.bDelta j).card :=
    Finset.sum_subset hBSsub fun j _ hj => by
      rw [Finset.mem_union, hBmem, hSmem] at hj
      push Not at hj
      have hmem : j ∈ B.StepClass {StepKind.redStep, .dregStep, .halted} := by
        rw [mem_stepClass_iff]
        rcases hk : B.stepperKind j with _ | _ | _ | _ | _
        · exact Set.mem_insert _ _
        · exact absurd hk hj.1
        · exact absurd hk hj.2
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
      rw [B.bDelta_trivial_step hmem, Finset.card_empty]
  have hSsum : ∑ j ∈ Sfs, (B.bDelta j).card = Sfs.card := by
    rw [Finset.sum_congr rfl fun j hj => B.card_bDelta_dboost_step
      ((B.mem_stepClass_singleton_iff .dboostStep j).mpr ((hSmem j).mp hj))]
    simp
  have hBseq_sum := B.card_bSeq_sum i
  rw [← hrest, Finset.sum_union hdisjBS, hSsum] at hBseq_sum
  have hBseq_lt_l : (B.bSeq i).card < B.l := B.cardBs_lt_l (B.validState_stepper i)
  have hsumB_le : (∑ j ∈ Bfs, (B.bDelta j).card) ≤ B.l - Sfs.card := by omega
  -- Real-number chain.
  have hcardB_le_k34 : (Bfs.card : ℝ) ≤ (B.k : ℝ) ^ ((3 : ℝ) / 4) := B.card_bblue_le_k big
  have h2ok_le : (2 : ℝ) ^ (okFun73 B.k) ≤ (1 / 2 : ℝ) ^ Bfs.card := by
    rw [← Real.rpow_natCast, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    unfold okFun73
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr
      (by linarith [hcardB_le_k34])
  have hprodeq : (1 / 2 : ℝ) ^ Bfs.card * B.μ ^ (∑ j ∈ Bfs, (B.bDelta j).card) =
      ∏ j ∈ Bfs, B.μ ^ (B.bDelta j).card / 2 := by
    rw [Finset.prod_congr rfl fun j _ => (mul_one_div (B.μ ^ (B.bDelta j).card) 2).symm,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, mul_comm]
  have hfinal_prod : ∏ j ∈ Bfs, B.μ ^ (B.bDelta j).card / 2 ≤
      ∏ j ∈ Bfs, ((B.xSeq (j + 1)).card : ℝ) / (B.xSeq j).card := by
    have hmupos := B.mu_pos
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
    have hjB : j ∈ B.StepClass {StepKind.bblueStep} :=
      (B.mem_stepClass_singleton_iff .bblueStep j).mpr ((hBmem j).mp hj)
    obtain ⟨S, -, hSeq, hSbound⟩ := B.bDelta_bblue_step hjB
    obtain ⟨hnt, -, -⟩ := (B.stepperKind_eq_bblueStep_iff j).mp
      ((B.mem_stepClass_singleton_iff .bblueStep j).mp hjB)
    have hXpos : (0 : ℝ) < ((B.xSeq j).card : ℝ) := by
      rw [TerminationCondition, not_or, not_le] at hnt
      exact_mod_cast (Nat.zero_le _).trans_lt hnt.1
    rw [hSeq, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hXpos]
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hSbound]
  calc (2 : ℝ) ^ (okFun73 B.k) * B.μ ^ (B.l - Sfs.card)
      ≤ (1 / 2 : ℝ) ^ Bfs.card * B.μ ^ (B.l - Sfs.card) :=
        mul_le_mul_of_nonneg_right h2ok_le (pow_nonneg B.mu_pos.le _)
    _ ≤ (1 / 2 : ℝ) ^ Bfs.card * B.μ ^ (∑ j ∈ Bfs, (B.bDelta j).card) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one B.mu_pos.le B.mu_lt_one.le hsumB_le)
          (by positivity)
    _ = _ := hprodeq
    _ ≤ _ := hfinal_prod

end Book

end CGMS

end X73

/-!
### `ok_fun_26`, `ok_fun_28`, `Big_X_7_5`

Lean counterpart of Isabelle's `ok_fun_26`, `ok_fun_28`, `Big_X_7_5` (`Bounding_X.thy`
lines 461–474): the two `o(k)` correction terms that `X_26_and_28` and `X_7_5` need, and the
combined size-threshold predicate. Here they are hypotheses;
Isabelle's `ok_fun_26`, `ok_fun_28` and `Big_X_7_5` facts are `CGMS.eventually_ok2628` in
`CGMS/Main/SizeConditions.lean`.
-/

section OkFun2628

namespace CGMS

/-- **`ok_fun_26 k`**: the explicit height upper bound `2·ln k/ε`, used
as an `o(k)` correction term in `X_26_and_28`/`X_7_5`. Lean counterpart
of Isabelle's `ok_fun_26` (`Bounding_X.thy` line 461). -/
@[expose] noncomputable def okFun26 (k : ℕ) : ℝ := 2 * Real.log k / eps k

/-- **`ok_fun_28 k`**: an `o(k)` correction term in `X_26_and_28`/
`X_7_5`. Lean counterpart of Isabelle's `ok_fun_28` (`Bounding_X.thy`
line 463). -/
@[expose] noncomputable def okFun28 (k : ℕ) : ℝ := -2 * (k : ℝ) ^ ((7 : ℝ) / 8)

/-- **`Big_X_7_5 μ l`**: the combined size threshold `X_26_and_28`/
`X_7_5` need. Lean counterpart of Isabelle's `Big_X_7_5`
(`Bounding_X.thy` lines 467–469). -/
@[expose] def BigX75 (μ : ℝ) (l : ℕ) : Prop :=
  BigBlue41 μ l ∧ BigRed53 μ l ∧ BigY65Bblue l ∧
    ∀ k ≥ l, BigHeightUpperBound k ∧ 16 ≤ k ∧ okFun26 k - okFun28 k ≤ k

end CGMS

end OkFun2628

/-!
### `sum_odds_even`, `sum_odds_odd`

Lean counterpart of Isabelle's `sum_odds_even`/`sum_odds_odd` (`Bounding_X.thy` lines 9–42):
telescoping `∑i<m, odd i, f(i+1) - f(i-1)` down to a single difference `f m - f 0` (or
`f(m-1) - f 0` when `m` is odd). This is a general, `Book`-independent real-valued fact needed by
`X_26`. It is proved via a single helper (`sum_odds_base`, induction on `n` for `m = 2n`) rather
than Isabelle's `less_induct` case split, since stepping two odd indices at a time (`2n`, `2n+1`)
matches the even/odd alternation directly.
-/

section SumOddsTelescope

namespace CGMS

/-- **Telescoping over odd indices below an even bound `2n`.** A
helper for `sum_odds_even`/`sum_odds_odd`, by induction on `n`. -/
private theorem sum_odds_base (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ (Finset.range (2 * n)).filter (fun i => ¬ Even i), (f (i + 1) - f (i - 1)) =
      f (2 * n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrange : Finset.range (2 * (n + 1)) =
        insert (2 * n + 1) (insert (2 * n) (Finset.range (2 * n))) := by
      have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
      rw [h1, Finset.range_add_one, Finset.range_add_one]
    rw [hrange, Finset.filter_insert, Finset.filter_insert]
    have hodd1 : ¬ Even (2 * n + 1) := by
      rw [Nat.even_add_one]; simp
    have heven2 : Even (2 * n) := even_two_mul n
    rw [ite_eq_left hodd1, ite_eq_right (by simp [heven2])]
    have hnotmem : (2 * n + 1) ∉ (Finset.range (2 * n)).filter (fun i => ¬ Even i) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [Finset.sum_insert hnotmem, ih]
    have e1 : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
    have e2 : 2 * n + 1 - 1 = 2 * n := by omega
    rw [e1, e2]
    ring

/-- **`sum_odds_even`**: for `m` even, `∑i<m, odd i, f(i+1) - f(i-1) =
f m - f 0`. Lean counterpart of Isabelle's `sum_odds_even`
(`Bounding_X.thy` lines 9–31). -/
theorem sum_odds_even (f : ℕ → ℝ) {m : ℕ} (hm : Even m) :
    ∑ i ∈ (Finset.range m).filter (fun i => ¬ Even i), (f (i + 1) - f (i - 1)) = f m - f 0 := by
  obtain ⟨n, hn⟩ := hm
  rw [show m = 2 * n by omega, sum_odds_base]

/-- **`sum_odds_odd`**: for `m` odd, `∑i<m, odd i, f(i+1) - f(i-1) =
f(m-1) - f 0`. Lean counterpart of Isabelle's `sum_odds_odd`
(`Bounding_X.thy` lines 33–42). -/
theorem sum_odds_odd (f : ℕ → ℝ) {m : ℕ} (hm : Odd m) :
    ∑ i ∈ (Finset.range m).filter (fun i => ¬ Even i), (f (i + 1) - f (i - 1)) =
      f (m - 1) - f 0 := by
  obtain ⟨n, hn⟩ := hm
  have hmeq : m - 1 = 2 * n := by omega
  have hrange_eq : Finset.range m = Finset.range (2 * n + 1) := by rw [show m = 2 * n + 1 by omega]
  rw [hrange_eq, Finset.range_add_one, Finset.filter_insert]
  have heven2n : Even (2 * n) := even_two_mul n
  rw [ite_eq_right (by simp [heven2n])]
  rw [hmeq, sum_odds_base]

end CGMS

end SumOddsTelescope

/-!
### `X_26`

Lean counterpart of the "26" half of Isabelle's `X_26_and_28` (`Bounding_X.thy` lines 502–507,
523–540): `∑i<halted_point, odd i, h(i+1) - h(i-1) ≤ ok_fun_26 k`, where `h i := hgt(pseq i)`
(as a real). It is split off from the full `X_26_and_28` obtains-block as its own standalone fact,
parallel to `le_sum_hgt_diff_bblueSteps`.
-/

section X26

namespace CGMS

namespace Book

variable (B : Book)

/-- **`X_26`**: `∑i<halted_point, odd i, hgt(pseq(i+1)) - hgt(pseq
(i-1)) ≤ ok_fun_26 k` (both cast to `ℝ`). Lean counterpart of the "26"
half of Isabelle's `X_26_and_28` (`Bounding_X.thy` lines 502–507,
523–540). -/
theorem sum_hgt_diff_odd_le (big : BigHeightUpperBound B.k) :
    ∑ i ∈ (Finset.range B.haltedPoint).filter (fun i => ¬ Even i),
      ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) ≤ okFun26 B.k := by
  set h : ℕ → ℝ := fun i => (B.hgt (B.pseq i) : ℝ) with hhdef
  have hsum_le : ∑ i ∈ (Finset.range B.haltedPoint).filter (fun i => ¬ Even i),
      (h (i + 1) - h (i - 1)) ≤ h B.haltedPoint - h 0 := by
    rcases Nat.even_or_odd B.haltedPoint with heven | hodd
    · rw [sum_odds_even h heven]
    · have hnotH : B.haltedPoint - 1 ∉ B.StepClass {StepKind.halted} := by
        rw [B.haltedPoint_minimal]; have := hodd.pos; omega
      have hnt : ¬ B.TerminationCondition (B.xSeq (B.haltedPoint - 1)) (B.ySeq (B.haltedPoint - 1))
          := by
        rw [← B.stepperKind_eq_halted_iff]
        exact (B.mem_stepClass_singleton_iff .halted _).not.mp hnotH
      have heven' : Even (B.haltedPoint - 1) := by
        obtain ⟨m, hm⟩ := hodd
        exact ⟨m, by omega⟩
      have hmono := B.y_6_5_degreeReg ((B.mem_stepClass_singleton_iff .dregStep _).mpr
        ((B.stepperKind_eq_dregStep_iff _).mpr ⟨hnt, heven'⟩))
      rw [show B.haltedPoint - 1 + 1 = B.haltedPoint by have := hodd.pos; omega] at hmono
      rw [sum_odds_odd h hodd]
      have : h (B.haltedPoint - 1) ≤ h B.haltedPoint := Nat.cast_le.mpr hmono
      linarith
  have hp0 : (0 : ℝ) ≤ h 0 := by positivity
  have hple1 : B.pseq B.haltedPoint ≤ 1 := genDensity_le_one _ _ _
  have hhp_le : h B.haltedPoint ≤ okFun26 B.k := B.height_upper_bound hple1 big
  linarith

end Book

end CGMS

end X26

/-!
### `X_28`

Lean counterpart of the "28" half of Isabelle's `X_26_and_28` (`Bounding_X.thy` lines 508–522):
`ok_fun_28 k ≤ ∑i∈Step_class{bblue_step}, h(i+1) - h(i-1)`, where `h i := hgt(pseq i)` (as a
real). It is split off from the full `X_26_and_28` obtains-block as its own standalone fact,
parallel to `sum_hgt_diff_odd_le`.
-/

section X28

namespace CGMS

namespace Book

variable (B : Book)

/-- **`X_28`**: `ok_fun_28 k ≤ ∑i∈Step_class{bblue_step}, hgt(pseq
(i+1)) - hgt(pseq(i-1))` (both cast to `ℝ`). Lean counterpart of the
"28" half of Isabelle's `X_26_and_28` (`Bounding_X.thy` lines 508–522).
-/
theorem le_sum_hgt_diff_bblueSteps (big : BigX75 B.μ B.l) :
    okFun28 B.k ≤ ∑ i ∈ B.stepClass_bblueStep_finite.toFinset,
      ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) := by
  obtain ⟨hBlim, -, hbigY65B, -⟩ := big
  set Bfs := B.stepClass_bblueStep_finite.toFinset with hBfsdef
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hcard : (B.k : ℝ) ^ ((1 : ℝ) / 8) * Bfs.card ≤ (B.k : ℝ) ^ ((7 : ℝ) / 8) := by
    calc (B.k : ℝ) ^ ((1 : ℝ) / 8) * Bfs.card
        ≤ (B.k : ℝ) ^ ((1 : ℝ) / 8) * (B.k : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left (B.card_bblue_le_k hBlim) (Real.rpow_nonneg hkpos.le _)
      _ = (B.k : ℝ) ^ ((7 : ℝ) / 8) := by rw [← Real.rpow_add hkpos]; norm_num
  have hepsinv : eps B.k ^ ((-1 : ℝ) / 2) = (B.k : ℝ) ^ ((1 : ℝ) / 8) := by
    unfold eps
    rw [← Real.rpow_mul hkpos.le]
    congr 1
    norm_num
  have hsum_ge : ∑ _i ∈ Bfs, (-2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤
      ∑ i ∈ Bfs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) :=
    Finset.sum_le_sum fun i hi => by
      have hiB : i ∈ B.StepClass {StepKind.bblueStep} := by
        rwa [hBfsdef, Set.Finite.mem_toFinset] at hi
      linarith [B.hgt_succ_ge_of_bblueStep hiB hbigY65B]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
  unfold okFun28
  rw [hepsinv] at hsum_ge
  linarith

end Book

end CGMS

end X28

/-!
### `dboost_star`, `bigbeta`

Lean counterpart of Isabelle's `dboost_star`/`bigbeta` and their basic properties
(`Bounding_X.thy` lines 51–162): the "moderate" density-boost steps and a harmonic-mean-style
aggregate of `beta` over them.
-/

section BigBeta

namespace CGMS

namespace Book

variable (B : Book)

/-- **`dboost_star`**: the density-boost steps at which the height
increase is at most `ε^(-1/4)`. Lean counterpart of Isabelle's
`dboost_star` (`Bounding_X.thy` lines 51–52). -/
@[expose] def dboostStar : Set ℕ :=
  {i | i ∈ B.StepClass {StepKind.dboostStep} ∧
    (B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq i) : ℝ) ≤ eps B.k ^ ((-1 : ℝ) / 4)}

/-- **`dboost_star` consists of density-boost steps.** -/
theorem dboostStar_subset : B.dboostStar ⊆ B.StepClass {StepKind.dboostStep} :=
  fun _ hi => hi.1

/-- **`dboost_star` is finite**, being a subset of the finite set of density-boost steps. -/
theorem finite_dboostStar : B.dboostStar.Finite :=
  Set.Finite.subset (B.stepClass_bblueDboost_finite.subset
    (fun _ hi => B.mem_stepClass_iff.mpr (Or.inr (B.mem_stepClass_iff.mp hi))))
    B.dboostStar_subset

open Classical in
/-- **`bigbeta`**: `μ` if `dboost_star` is empty, else the harmonic-
mean-style aggregate `card(dboost_star) * (∑_{i∈dboost_star} 1/beta
i)⁻¹`. Lean counterpart of Isabelle's `bigbeta` (`Bounding_X.thy` lines
54–55). -/
@[expose] noncomputable def bigbeta : ℝ :=
  if B.dboostStar = ∅ then B.μ
  else (B.finite_dboostStar.toFinset.card : ℝ) *
    (∑ i ∈ B.finite_dboostStar.toFinset, (B.beta i)⁻¹)⁻¹

/-- **`bigbeta ≥ 0`**: `bigbeta` is nonnegative. -/
theorem bigbeta_ge0 : 0 ≤ B.bigbeta := by
  unfold bigbeta
  split_ifs with h
  · exact B.mu_pos.le
  · apply mul_nonneg (Nat.cast_nonneg _)
    exact inv_nonneg.mpr (Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (B.beta_ge0 i)))

/-- **`bigbeta ≥ 1/k²`**. Lean counterpart of Isabelle's
`bigbeta_ge_square` (`Bounding_X.thy` lines 66–96). -/
theorem bigbeta_ge_square (big : BigRed53 B.μ B.l) : 1 / (B.k : ℝ) ^ 2 ≤ B.bigbeta := by
  have hkmu : 1 / (B.k : ℝ) ^ 2 ≤ B.μ := (big.2 B.k B.l_le_k).2.1
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  unfold bigbeta
  split_ifs with h
  · exact hkmu
  · have hne : B.finite_dboostStar.toFinset.Nonempty :=
      B.finite_dboostStar.toFinset_nonempty.mpr (Set.nonempty_iff_ne_empty.mpr h)
    have hRk : ∀ i ∈ B.finite_dboostStar.toFinset, 1 / (B.k : ℝ) ^ 2 ≤ B.beta i := by
      intro i hi
      rw [B.finite_dboostStar.mem_toFinset] at hi
      have hiDB : i ∈ B.StepClass {StepKind.dboostStep} := B.dboostStar_subset hi
      exact (B.pseq_le_succ_and_beta_ge_of_dboostStep hiDB big).2
    have hbetapos : ∀ i ∈ B.finite_dboostStar.toFinset, 0 < B.beta i := by
      intro i hi
      have hRki := hRk i hi
      have hk2pos : (0 : ℝ) < 1 / (B.k : ℝ) ^ 2 := by positivity
      linarith
    have hk2pos : (0 : ℝ) < (B.k : ℝ) ^ 2 := by positivity
    have hinv_le : ∀ i ∈ B.finite_dboostStar.toFinset, (B.beta i)⁻¹ ≤ (B.k : ℝ) ^ 2 := by
      intro i hi
      have hbpos := hbetapos i hi
      have hRki := hRk i hi
      rw [inv_le_comm₀ hbpos hk2pos]
      rwa [inv_eq_one_div]
    have hsum_le : (∑ i ∈ B.finite_dboostStar.toFinset, (B.beta i)⁻¹) ≤
        B.finite_dboostStar.toFinset.card * (B.k : ℝ) ^ 2 := by
      calc (∑ i ∈ B.finite_dboostStar.toFinset, (B.beta i)⁻¹) ≤
          ∑ _i ∈ B.finite_dboostStar.toFinset, (B.k : ℝ) ^ 2 :=
            Finset.sum_le_sum hinv_le
        _ = B.finite_dboostStar.toFinset.card * (B.k : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_pos : (0 : ℝ) < ∑ i ∈ B.finite_dboostStar.toFinset, (B.beta i)⁻¹ :=
      Finset.sum_pos (fun i hi => inv_pos.mpr (hbetapos i hi)) hne
    have hcardpos : (0 : ℝ) < B.finite_dboostStar.toFinset.card := by
      exact_mod_cast Finset.card_pos.mpr hne
    have hinv_ge : (B.finite_dboostStar.toFinset.card * (B.k : ℝ) ^ 2)⁻¹ ≤
        (∑ i ∈ B.finite_dboostStar.toFinset, (B.beta i)⁻¹)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le hsum_pos hsum_le
    have hfinal := mul_le_mul_of_nonneg_left hinv_ge hcardpos.le
    have hlhseq : (B.finite_dboostStar.toFinset.card : ℝ) *
        (B.finite_dboostStar.toFinset.card * (B.k : ℝ) ^ 2)⁻¹ = 1 / (B.k : ℝ) ^ 2 := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hcardpos.ne', one_mul, inv_eq_one_div]
    rwa [hlhseq] at hfinal

end Book

end CGMS

end BigBeta
