/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.BoundingX.RedBlueSteps
import LeanPool.CGMS.RedSteps.Lemma
import Mathlib.Analysis.MeanInequalities
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Lemma

/-!
# Bounding the size of `X`: Lemmas 7.4, 7.5 and 7.10

This file contains the middle part of the estimates on the size of `Xseq i` along the step
sequence of a book `B`. Lemma 7.5 bounds the number of "immoderate" density-boost steps (those
where the height jumps by at least `ε^(-1/4)`) by `3·ε^(1/4)·k`, using the sum over odd steps of
the height increments (`sum_hgt_diff_bounds`). Lemma 7.4 bounds the product of the ratios
`card (Xseq (i+1)) / card (Xseq i)` over the density-boost steps in terms of `bigbeta`, by
splitting the steps into moderate and immoderate ones and applying the weighted AM-GM inequality
to the former. Lemma 7.10 bounds the number of red and density-boost steps at which the height
jumps by at least `ε^(-1/4)`. The file also records the basic properties of `bigbeta`.

This file translates part of the Isabelle theory `Bounding_X.thy` (lines 98–1090) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.card_dboostSteps_sdiff_star_le`: Lemma 7.5, the bound on the number of immoderate
  density-boost steps.
* `CGMS.Book.sum_hgt_diff_bounds`: the two height estimates `sum_hgt_diff_odd_le` and
  `le_sum_hgt_diff_bblueSteps` combined.
* `CGMS.Book.prod_card_xSeq_ratio_dboostSteps_ge`: Lemma 7.4, the product bound over density-boost
  steps.
* `CGMS.Book.x74_immoderate_bound`, `CGMS.Book.x74_moderate_bound`: the two halves of the
  proof of Lemma 7.4.
* `CGMS.Book.bigbeta_gt0`, `CGMS.Book.bigbeta_less1`, `CGMS.Book.bigbeta_le`: basic properties of
  `bigbeta`.
* `CGMS.Book.beta_eq_ratio`: at a density-boost step, `beta i` is the ratio of consecutive sizes
  of `Xseq`.
* `CGMS.Book.card_steps_inter_hgtJump_le`: Lemma 7.10, the bound on the number of height jumps in
  `C`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `X_7_5`'s partition identity

Lean counterpart of the partition fact inside Isabelle's `X_7_5` (`Bounding_X.thy` lines
622–632): `Step_class{bblue_step} ∪ (Step_class{red_step} ∪ Step_class{dboost_step}) =
{i<halted_point | odd i}`. As for `sum_hgt_diff_odd_le`, this works directly with the odd-index
`Finset` rather
than a separate `Finset` for `Step_class{dreg_step}`.
-/

section X75Partition

namespace CGMS

namespace Book

variable (B : Book)

/-- **`X_7_5`'s partition identity**: `Step_class{bblue_step} ∪
(Step_class{red_step} ∪ Step_class{dboost_step}) = {i<halted_point |
odd i}` (as `Finset`s). Lean counterpart of Isabelle's partition fact
(`Bounding_X.thy` lines 622–632). -/
theorem x75_partition_union :
    B.stepClass_bblueStep_finite.toFinset ∪
        (B.redSteps B.haltedPoint ∪ B.stepClass_dboostStep_finite.toFinset) =
      (Finset.range B.haltedPoint).filter (fun i => ¬ Even i) := by
  have hRmem : ∀ i, i ∈ B.redSteps B.haltedPoint ↔ i ∈ B.StepClass {StepKind.redStep} := by
    intro i; rw [B.stepClass_redStep_eq, Finset.mem_coe]
  ext i
  rw [Finset.mem_union, Finset.mem_union, hRmem, Finset.mem_filter, Finset.mem_range,
    Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  constructor
  · intro hi
    have hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := by
      rw [mem_stepClass_iff] at hi ⊢
      rcases hi with hb | hr | hd
      · exact Or.inr (Or.inl hb)
      · exact Or.inl hr
      · exact Or.inr (Or.inr hd)
    have hodd : ¬ Even i := B.step_odd hiRBS
    have hne : B.stepperKind i ≠ .halted := by
      rw [mem_stepClass_iff] at hiRBS
      rcases hiRBS with h | h | h <;> rw [h] <;> decide
    exact ⟨(B.haltedPoint_minimal' i).mp hne, hodd⟩
  · rintro ⟨hlt, hodd⟩
    have hnt : ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) :=
      (B.stepperKind_eq_halted_iff i).not.mp ((B.haltedPoint_minimal' i).mpr hlt)
    have hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} :=
      B.mem_stepClass_iff.mpr ((B.stepperKind_mem_RBS_iff i).mpr ⟨hnt, hodd⟩)
    rw [mem_stepClass_iff] at hiRBS
    rcases hiRBS with hr | hb | hd
    · exact Or.inr (Or.inl hr)
    · exact Or.inl hb
    · exact Or.inr (Or.inr hd)

/-- **`Step_class{bblue_step}` and `Step_class{red_step}∪Step_class
{dboost_step}` are disjoint.** -/
theorem x75_disjoint_B_RS :
    Disjoint B.stepClass_bblueStep_finite.toFinset
      (B.redSteps B.haltedPoint ∪ B.stepClass_dboostStep_finite.toFinset) := by
  rw [Finset.disjoint_left]
  intro i hiB hiRS
  rw [Set.Finite.mem_toFinset] at hiB
  rw [Finset.mem_union] at hiRS
  have hRmem : i ∈ B.redSteps B.haltedPoint ↔ i ∈ B.StepClass {StepKind.redStep} := by
    rw [B.stepClass_redStep_eq, Finset.mem_coe]
  rw [mem_stepClass_iff, Set.mem_singleton_iff] at hiB
  rcases hiRS with hiR | hiS
  · rw [hRmem, mem_stepClass_iff, Set.mem_singleton_iff] at hiR
    rw [hiB] at hiR; exact absurd hiR (by decide)
  · rw [Set.Finite.mem_toFinset, mem_stepClass_iff, Set.mem_singleton_iff] at hiS
    rw [hiB] at hiS; exact absurd hiS (by decide)

/-- **`Step_class{red_step}` and `Step_class{dboost_step}` are
disjoint.** -/
theorem x75_disjoint_R_S :
    Disjoint (B.redSteps B.haltedPoint) B.stepClass_dboostStep_finite.toFinset := by
  rw [Finset.disjoint_left]
  intro i hiR hiS
  have hRmem : i ∈ B.redSteps B.haltedPoint ↔ i ∈ B.StepClass {StepKind.redStep} := by
    rw [B.stepClass_redStep_eq, Finset.mem_coe]
  rw [hRmem, mem_stepClass_iff, Set.mem_singleton_iff] at hiR
  rw [Set.Finite.mem_toFinset, mem_stepClass_iff, Set.mem_singleton_iff] at hiS
  rw [hiR] at hiS; exact absurd hiS (by decide)

end Book

end CGMS

end X75Partition

/-!
### `X_7_5`'s `R`/`S` sum bounds

Lean counterpart of the two `sum_mono`-based bounds inside Isabelle's `X_7_5` (`Bounding_X.thy`
lines 570–597): a lower bound on `∑i∈Step_class{dboost_step}, h(i+1)-h(i-1)` in terms of
`card(Step_class{dboost_step}\dboost_star)`, and a lower bound on
`∑i∈Step_class{red_step}, h(i+1)-h(i-1)`. These are combined via `sum.union_disjoint` into
Isabelle's local fact "27".
-/

section X75RSBounds

namespace CGMS

namespace Book

variable (B : Book)

/-- At a red/bblue/dboost step `i > 0`, the height has not decreased since step `i - 1`
(which is a degree-regularisation step). -/
private lemma pos_and_hgt_pred_le {i : ℕ}
    (hi : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep}) :
    0 < i ∧ B.hgt (B.pseq (i - 1)) ≤ B.hgt (B.pseq i) := by
  have hipos : 0 < i := by
    rcases i with _ | n
    · exact absurd (by decide : Even 0) (B.step_odd hi)
    · exact Nat.succ_pos n
  refine ⟨hipos, ?_⟩
  have hieq : i - 1 + 1 = i := by omega
  have hmono := B.y_6_5_degreeReg (B.dreg_before_step (by rw [hieq]; exact hi))
  rwa [hieq] at hmono

/-- **Pointwise bound at `i ∈ Step_class{dboost_step}\dboost_star`**:
`ε^(-1/4) ≤ hgt(pseq(i+1)) - hgt(pseq(i-1))`. -/
theorem x75_pointwise_S_diff {i : ℕ} (hiS : i ∈ B.StepClass {StepKind.dboostStep})
    (hiSS : i ∉ B.dboostStar) :
    eps B.k ^ ((-1 : ℝ) / 4) ≤ (B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ) := by
  have hmono := (B.pos_and_hgt_pred_le
    (B.mem_stepClass_iff.mpr (Or.inr (Or.inr (B.mem_stepClass_iff.mp hiS))))).2
  have hgt_mono' : (B.hgt (B.pseq (i - 1)) : ℝ) ≤ (B.hgt (B.pseq i) : ℝ) := by exact_mod_cast hmono
  have hnotSS : ¬ ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq i) : ℝ) ≤ eps B.k ^ ((-1 : ℝ) / 4))
      := fun hcon => hiSS ⟨hiS, hcon⟩
  push Not at hnotSS
  linarith

/-- **Pointwise bound at `i ∈ dboost_star`**: `0 ≤ hgt(pseq(i+1)) -
hgt(pseq(i-1))`. -/
theorem x75_pointwise_SS_nonneg {i : ℕ} (hiSS : i ∈ B.dboostStar) (big : BigRed53 B.μ B.l) :
    (0 : ℝ) ≤ (B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ) := by
  have hiS : i ∈ B.StepClass {StepKind.dboostStep} := B.dboostStar_subset hiSS
  have h := B.y_6_4_dbooSt hiS big
  have := B.hgt_mono h
  have : (B.hgt (B.pseq (i - 1)) : ℝ) ≤ (B.hgt (B.pseq (i + 1)) : ℝ) := by exact_mod_cast this
  linarith [this]

/-- **`X_7_5`'s `S`-sum bound**: `ε^(-1/4)·card(Step_class{dboost_
step}\dboost_star) ≤ ∑i∈Step_class{dboost_step}, hgt(pseq(i+1)) - hgt
(pseq(i-1))`. -/
theorem x75_S_bound (big : BigRed53 B.μ B.l) :
    eps B.k ^ ((-1 : ℝ) / 4) *
        (B.stepClass_dboostStep_finite.toFinset \ B.finite_dboostStar.toFinset).card ≤
      ∑ i ∈ B.stepClass_dboostStep_finite.toFinset,
        ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) := by
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set SSfs := B.finite_dboostStar.toFinset with hSSfsdef
  have hsub : SSfs ⊆ Sfs := fun i hi => by
    rw [hSSfsdef, Set.Finite.mem_toFinset] at hi
    rw [hSfsdef, Set.Finite.mem_toFinset]
    exact B.dboostStar_subset hi
  have h1 : eps B.k ^ ((-1 : ℝ) / 4) * (Sfs \ SSfs).card ≤
      ∑ i ∈ Sfs \ SSfs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
    rw [Finset.mem_sdiff, hSfsdef, hSSfsdef, Set.Finite.mem_toFinset,
      Set.Finite.mem_toFinset] at hi
    exact B.x75_pointwise_S_diff hi.1 hi.2
  have h2 : 0 ≤ ∑ i ∈ SSfs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) :=
    Finset.sum_nonneg fun i hi => by
      rw [hSSfsdef, Set.Finite.mem_toFinset] at hi
      exact B.x75_pointwise_SS_nonneg hi big
  rw [← Finset.sum_sdiff hsub]
  linarith

/-- **Pointwise bound at `i ∈ Step_class{red_step}`**: `-2 ≤ hgt(pseq
(i+1)) - hgt(pseq(i-1))`. -/
theorem x75_pointwise_R {i : ℕ} (hiR : i ∈ B.StepClass {StepKind.redStep}) (hk16 : 16 ≤
    B.k) :
    (-2 : ℝ) ≤ (B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ) := by
  have hmono := (B.pos_and_hgt_pred_le
    (B.mem_stepClass_iff.mpr (Or.inl (B.mem_stepClass_iff.mp hiR)))).2
  have h1 : B.hgt (B.pseq i) ≤ B.hgt (B.pseq (i + 1)) + 2 := by
    have := B.hgt_succ_ge_of_redStep hiR hk16
    omega
  have h2 : (B.hgt (B.pseq (i - 1)) : ℝ) ≤ B.hgt (B.pseq (i + 1)) + 2 := by
    exact_mod_cast hmono.trans h1
  linarith

/-- **`X_7_5`'s `R`-sum bound**: `-2·card(Step_class{red_step}) ≤
∑i∈Step_class{red_step}, hgt(pseq(i+1)) - hgt(pseq(i-1))`. -/
theorem x75_R_bound (hk16 : 16 ≤ B.k) :
    (-2 : ℝ) * (B.redSteps B.haltedPoint).card ≤
      ∑ i ∈ B.redSteps B.haltedPoint,
        ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) := by
  rw [mul_comm, ← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
  rw [← Finset.mem_coe, ← B.stepClass_redStep_eq] at hi
  exact B.x75_pointwise_R hi hk16

end Book

end CGMS

end X75RSBounds

/-!
### `X_7_5`

Lean counterpart of Isabelle's `X_7_5` (`Bounding_X.thy` lines 558–651), Lemma 7.5:
`card(Step_class{dboost_step}\dboost_star) ≤ 3·ε^(1/4)·k`. The proof chains `x75_S_bound` and
`x75_R_bound` (via `x75_disjoint_R_S`) into a single `R∪S` bound, then uses `x75_partition_union`
(turning the sum over `B∪(R∪S)` into the odd-index sum already bounded by `sum_hgt_diff_odd_le` and
`le_sum_hgt_diff_bblueSteps`), and
finally solves the resulting linear inequality for `card(dboost_step\dboost_star)`.
-/

section X75

namespace CGMS

namespace Book

variable (B : Book)

/-- Multiplying `ε^(-1/4) * a ≤ c` through by `ε^(1/4)`. -/
private lemma le_mul_eps_of_eps_inv_mul_le {k : ℕ} (hk : 0 < k) {a c : ℝ}
    (h : eps k ^ ((-1 : ℝ) / 4) * a ≤ c) : a ≤ c * eps k ^ ((1 : ℝ) / 4) := by
  have h1 : eps k ^ ((-1 : ℝ) / 4) * eps k ^ ((1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add (eps_pos hk)]; norm_num
  calc a = a * (eps k ^ ((-1 : ℝ) / 4) * eps k ^ ((1 : ℝ) / 4)) := by rw [h1, mul_one]
    _ = eps k ^ ((-1 : ℝ) / 4) * a * eps k ^ ((1 : ℝ) / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (eps_pos hk).le _)

/-- **`X_7_5`**: `card(Step_class{dboost_step}\dboost_star) ≤ 3·ε^(1/4)·k`. Lean counterpart of
Isabelle's `X_7_5` (`Bounding_X.thy` lines 558–651), Lemma 7.5. -/
theorem card_dboostSteps_sdiff_star_le (big : BigX75 B.μ B.l) :
    ((B.stepClass_dboostStep_finite.toFinset \ B.finite_dboostStar.toFinset).card : ℝ) ≤
      3 * eps B.k ^ ((1 : ℝ) / 4) * B.k := by
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set SSfs := B.finite_dboostStar.toFinset with hSSfsdef
  set Bfs := B.stepClass_bblueStep_finite.toFinset with hBfsdef
  set Rfs := B.redSteps B.haltedPoint with hRfsdef
  set OddFs := (Finset.range B.haltedPoint).filter (fun i => ¬ Even i) with hOddFsdef
  have hbigR53 : BigRed53 B.μ B.l := big.2.1
  have hbigK16 : 16 ≤ B.k := (big.2.2.2 B.k B.l_le_k).2.1
  -- Step 1: combine `x75_S_bound`/`x75_R_bound` into a single `R∪S` bound.
  have hS := B.x75_S_bound hbigR53
  have hR := B.x75_R_bound hbigK16
  have hRS_union : ∑ i ∈ Rfs ∪ Sfs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) =
      ∑ i ∈ Rfs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) +
        ∑ i ∈ Sfs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) :=
    Finset.sum_union B.x75_disjoint_R_S
  have hRS_bound : eps B.k ^ ((-1 : ℝ) / 4) * (Sfs \ SSfs).card - 2 * Rfs.card ≤
      ∑ i ∈ Rfs ∪ Sfs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) := by
    rw [hRS_union]; linarith [hS, hR]
  -- Step 2: add `le_sum_hgt_diff_bblueSteps`'s bblue-step bound.
  have h28 := B.le_sum_hgt_diff_bblueSteps big
  have hB_plus_RS : okFun28 B.k + (eps B.k ^ ((-1 : ℝ) / 4) * (Sfs \ SSfs).card - 2 * Rfs.card) ≤
      ∑ i ∈ Bfs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) +
        ∑ i ∈ Rfs ∪ Sfs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) := by
    linarith [h28, hRS_bound]
  -- Step 3: `∑_B + ∑_{R∪S} = ∑_{B∪(R∪S)} = ∑_{OddFs}` (the partition identity).
  have hunion_eq : Bfs ∪ (Rfs ∪ Sfs) = OddFs := B.x75_partition_union
  have hB_RS_split : ∑ i ∈ Bfs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) +
      ∑ i ∈ Rfs ∪ Sfs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) =
      ∑ i ∈ OddFs, ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) := by
    rw [← hunion_eq]
    exact (Finset.sum_union B.x75_disjoint_B_RS).symm
  -- Step 4: `∑_{OddFs} ≤ ok_fun_26 k` (`sum_hgt_diff_odd_le`).
  have h26 := B.sum_hgt_diff_odd_le ((big.2.2.2 B.k B.l_le_k).1)
  have hchain : okFun28 B.k + (eps B.k ^ ((-1 : ℝ) / 4) * (Sfs \ SSfs).card - 2 * Rfs.card) ≤
      okFun26 B.k := by
    rw [hB_RS_split] at hB_plus_RS
    linarith [hB_plus_RS, h26]
  -- Step 5: `card R < k`, `ok_fun_26 k - ok_fun_28 k ≤ k`, then multiply by `ε^(1/4)`.
  have hRlt : Rfs.card < B.k := by
    have h := B.red_step_limit
    rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
    exact h
  have hok : okFun26 B.k - okFun28 B.k ≤ B.k := (big.2.2.2 B.k B.l_le_k).2.2
  have := le_mul_eps_of_eps_inv_mul_le (B.toNoCliques.k_pos)
    (a := ((Sfs \ SSfs).card : ℝ)) (c := 3 * B.k) (by
      have : (Rfs.card : ℝ) < B.k := by exact_mod_cast hRlt
      linarith)
  linarith

end Book

end CGMS

end X75

/-!
### `Big_X_7_4`, `ok_fun_74`

Lean counterpart of Isabelle's `Big_X_7_4`, `ok_fun_74` (`Bounding_X.thy` lines 657–672): the size
threshold and `o(k)` correction term that `X_7_4` needs. Both are hypotheses
here; they are discharged for the main proof in `CGMS.eventually_main11_composite`
(`CGMS/Main/SizeConditions.lean`) and, uniformly in `μ`, in `CGMS.composite_of`
(`CGMS/Main/Numerics.lean`).
-/

section OkFun74

namespace CGMS

/-- **`Big_X_7_4 μ l`**: the size threshold `X_7_4` needs. Lean
counterpart of Isabelle's `Big_X_7_4` (`Bounding_X.thy` lines 658–659).
-/
@[expose] def BigX74 (μ : ℝ) (l : ℕ) : Prop := BigX75 μ l ∧ BigRed53 μ l

/-- **`ok_fun_74 k`**: the `o(k)` correction term in `X_7_4`'s
asymptotic bound. Lean counterpart of Isabelle's `ok_fun_74`
(`Bounding_X.thy` line 671). -/
@[expose]
noncomputable def okFun74 (k : ℕ) : ℝ := -6 * eps k ^ ((1 : ℝ) / 4) * k * Real.log k / Real.log 2

end CGMS

end OkFun74

/-!
### `beta_gt0`, `bigbeta_gt0`, `bigbeta_less1`, `bigbeta_le`

Lean counterpart of the remaining basic `bigbeta` properties (`Bounding_X.thy` lines 98–162),
completing the first proposition of `Bounding_X.thy`.
-/

section BigBeta2

namespace CGMS

namespace Book

variable (B : Book)

/-- **`beta i > 0`** at a density-boost step. Lean counterpart of Isabelle's `beta_gt0`
(`Red_Steps.thy` lines 905–908), immediate from the bound `beta i ≥ 1/k²` of `Red_5_3`. -/
theorem beta_gt0 {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dboostStep})
    (big : BigRed53 B.μ B.l) : 0 < B.beta i := by
  have h := (B.pseq_le_succ_and_beta_ge_of_dboostStep hi big).2
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hk2pos : (0 : ℝ) < 1 / (B.k : ℝ) ^ 2 := by positivity
  unfold beta
  linarith

/-- **`bigbeta > 0`**. Lean counterpart of Isabelle's `bigbeta_gt0`
(`Bounding_X.thy` lines 98–101). -/
theorem bigbeta_gt0 (big : BigRed53 B.μ B.l) : 0 < B.bigbeta := by
  have h := B.bigbeta_ge_square big
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hk2pos : (0 : ℝ) < 1 / (B.k : ℝ) ^ 2 := by positivity
  linarith

/-- Every density-boost step `i` has `beta i ≤ μ` (from `beta_le_mu`, specialised to
`dboostStep` membership). -/
theorem beta_le_mu_of_dboostStep {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dboostStep}) :
    B.beta i ≤ B.μ := by
  obtain ⟨hnt, _, hnmb, _⟩ := (B.stepperKind_eq_dboostStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .dboostStep i).mp hi)
  exact B.beta_le_mu hnt hnmb

/-- **`bigbeta < 1`**. Lean counterpart of Isabelle's `bigbeta_less1`
(`Bounding_X.thy` lines 103–135). -/
theorem bigbeta_less1 (big : BigRed53 B.μ B.l) : B.bigbeta < 1 := by
  unfold bigbeta
  split_ifs with h
  · exact B.mu_lt_one
  · have hne : B.finite_dboostStar.toFinset.Nonempty :=
      B.finite_dboostStar.toFinset_nonempty.mpr (Set.nonempty_iff_ne_empty.mpr h)
    have hstep : ∀ i ∈ B.finite_dboostStar.toFinset, 1 < (B.beta i)⁻¹ := by
      intro i hi
      rw [B.finite_dboostStar.mem_toFinset] at hi
      have hiDB := B.dboostStar_subset hi
      have hle : B.beta i ≤ B.μ := B.beta_le_mu_of_dboostStep hiDB
      have hgt0 := B.beta_gt0 hiDB big
      have hlt1 : B.beta i < 1 := lt_of_le_of_lt hle B.mu_lt_one
      have hcancel : B.beta i * (B.beta i)⁻¹ = 1 := mul_inv_cancel₀ hgt0.ne'
      nlinarith [hcancel, hlt1, hgt0]
    have hsum_lt : (∑ _i ∈ B.finite_dboostStar.toFinset, (1 : ℝ)) <
        ∑ i ∈ B.finite_dboostStar.toFinset, (B.beta i)⁻¹ :=
      Finset.sum_lt_sum_of_nonempty hne hstep
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
    have hsum_pos : (0 : ℝ) < ∑ i ∈ B.finite_dboostStar.toFinset, (B.beta i)⁻¹ :=
      lt_trans (by exact_mod_cast Finset.card_pos.mpr hne) hsum_lt
    rw [← div_eq_mul_inv, div_lt_one hsum_pos]
    exact hsum_lt

/-- **`bigbeta ≤ μ`**. Lean counterpart of Isabelle's `bigbeta_le`
(`Bounding_X.thy` lines 137–162). -/
theorem bigbeta_le (big : BigRed53 B.μ B.l) : B.bigbeta ≤ B.μ := by
  unfold bigbeta
  split_ifs with h
  · exact le_refl _
  · have hne : B.finite_dboostStar.toFinset.Nonempty :=
      B.finite_dboostStar.toFinset_nonempty.mpr (Set.nonempty_iff_ne_empty.mpr h)
    have hsum_pos : (0 : ℝ) < ∑ i ∈ B.finite_dboostStar.toFinset, (B.beta i)⁻¹ :=
      Finset.sum_pos (fun i hi => by
        rw [B.finite_dboostStar.mem_toFinset] at hi
        exact inv_pos.mpr (B.beta_gt0 (B.dboostStar_subset hi) big)) hne
    have hstep : ∀ i ∈ B.finite_dboostStar.toFinset, 1 ≤ B.μ * (B.beta i)⁻¹ := by
      intro i hi
      rw [B.finite_dboostStar.mem_toFinset] at hi
      have hiDB := B.dboostStar_subset hi
      have hle : B.beta i ≤ B.μ := B.beta_le_mu_of_dboostStep hiDB
      have hgt0 := B.beta_gt0 hiDB big
      have hcancel : B.beta i * (B.beta i)⁻¹ = 1 := mul_inv_cancel₀ hgt0.ne'
      have hinvpos : (0 : ℝ) ≤ (B.beta i)⁻¹ := (inv_pos.mpr hgt0).le
      nlinarith [hcancel, hle, hinvpos]
    have hsum_le : (∑ _i ∈ B.finite_dboostStar.toFinset, (1 : ℝ)) ≤
        ∑ i ∈ B.finite_dboostStar.toFinset, B.μ * (B.beta i)⁻¹ :=
      Finset.sum_le_sum hstep
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum_le
    rw [← div_eq_mul_inv, div_le_iff₀ hsum_pos]
    exact hsum_le

end Book

end CGMS

end BigBeta2

/-!
### `xseq_eq_filter_of_dboostStep`, `beta_eq_ratio`

Lean counterpart of the `next_state`-unfolding step Isabelle performs inline inside `X_7_4`'s
proof (`Bounding_X.thy` lines 700–706, Isabelle's local fact `β`): at a density-boost step `i`,
`Xseq (i+1)` is exactly the central vertex's blue-neighbourhood within `Xseq i`, so
`beta i = card(Xseq (i+1))/card(Xseq i)`. This mirrors the local `hXsucc` derivation in
`Red_5_2` (and `xseq_eq_filter_of_redStep`, the analogous red-step fact used for `X_7_2`),
extracted here as standalone facts.
-/

section XseqBlueTransition

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **At a density-boost step `i`, `Xseq (i+1) = (Xseq i).filter
(Blue.Adj (cvx i))`.** Lean counterpart of the `next_state`-unfolding
Isabelle performs inline inside `X_7_4`'s proof (`Bounding_X.thy` lines
700–702). -/
theorem xseq_eq_filter_of_dboostStep {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dboostStep}) :
    B.xSeq (i + 1) = (B.xSeq i).filter (B.Blue.Adj (B.cvx i)) := by
  obtain ⟨hnt, hodd, hmb, hnred⟩ := (B.stepperKind_eq_dboostStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .dboostStep i).mp hi)
  set X := B.xSeq i with hXdef
  set Y := B.ySeq i with hYdef
  set x := B.cvx i with hxdef
  have hxeq : x = B.chooseCentralVx X Y := by rw [hxdef, hXdef, hYdef]; rfl
  have hnred' : ¬ B.Reddish X Y (genDensity B.Red X Y) x := by rw [hxeq]; exact hnred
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

/-- **`beta i = card(Xseq(i+1))/card(Xseq i)`, at a density-boost step
`i`.** Lean counterpart of Isabelle's local fact `β` inside `X_7_4`'s
proof (`Bounding_X.thy` lines 698–706). -/
theorem beta_eq_ratio {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dboostStep}) :
    B.beta i = ((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card := by
  unfold beta
  rw [B.xseq_eq_filter_of_dboostStep hi]

end Book

end CGMS

end XseqBlueTransition

/-!
### `X_7_4`'s "immoderate steps" bound

Lean counterpart of the first `finally`-block inside Isabelle's `X_7_4` (`Bounding_X.thy`
lines 706–723, labelled `A`): `2 powr ok_fun_74 k ≤ ∏i∈Step_class{dboost_step}\dboost_star, beta i`.
-/

section X74Immoderate

namespace CGMS

namespace Book

variable (B : Book)

/-- **`X_7_4`'s "immoderate steps" bound**: `2 ^ ok_fun_74 k ≤
∏i∈Step_class{dboost_step}\dboost_star, beta i`. Lean counterpart of
Isabelle's local fact `A` inside `X_7_4`'s proof (`Bounding_X.thy`
lines 706–723). -/
theorem x74_immoderate_bound (big53 : BigRed53 B.μ B.l) (big75 : BigX75 B.μ B.l) :
    (2 : ℝ) ^ (okFun74 B.k) ≤
      ∏ i ∈ B.stepClass_dboostStep_finite.toFinset \ B.finite_dboostStar.toFinset, B.beta i := by
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set SSfs := B.finite_dboostStar.toFinset with hSSfsdef
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hSdiff_mem : ∀ i ∈ Sfs \ SSfs, i ∈ B.StepClass {StepKind.dboostStep} := fun i hi => by
    rw [Finset.mem_sdiff, hSfsdef, Set.Finite.mem_toFinset] at hi
    exact hi.1
  have hbeta_pos : ∀ i ∈ Sfs \ SSfs, 0 < B.beta i := fun i hi => B.beta_gt0 (hSdiff_mem i hi) big53
  have hinv_le : ∀ i ∈ Sfs \ SSfs, (B.beta i)⁻¹ ≤ (B.k : ℝ) ^ 2 := fun i hi => by
    have hR53 := (B.pseq_le_succ_and_beta_ge_of_dboostStep (hSdiff_mem i hi) big53).2
    rw [inv_le_comm₀ (hbeta_pos i hi) (by positivity : (0 : ℝ) < (B.k : ℝ) ^ 2)]
    rwa [inv_eq_one_div]
  have hprod_le : ∏ i ∈ Sfs \ SSfs, (B.beta i)⁻¹ ≤ ∏ _i ∈ Sfs \ SSfs, (B.k : ℝ) ^ 2 :=
    Finset.prod_le_prod₀ (fun i hi => (inv_pos.mpr (hbeta_pos i hi)).le) hinv_le
  rw [Finset.prod_const] at hprod_le
  have hcard_le : ((Sfs \ SSfs).card : ℝ) ≤ 3 * eps B.k ^ ((1 : ℝ) / 4) * B.k :=
      B.card_dboostSteps_sdiff_star_le big75
  have hchain : ∏ i ∈ Sfs \ SSfs, (B.beta i)⁻¹ ≤ (2 : ℝ) ^ (-okFun74 B.k) := by
    calc ∏ i ∈ Sfs \ SSfs, (B.beta i)⁻¹ ≤ ((B.k : ℝ) ^ 2) ^ (Sfs \ SSfs).card := hprod_le
      _ = (B.k : ℝ) ^ ((2 * (Sfs \ SSfs).card : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, pow_mul]
      _ ≤ (B.k : ℝ) ^ (2 * (3 * eps B.k ^ ((1 : ℝ) / 4) * B.k)) := by
          apply Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr B.toNoCliques.k_pos.ne')
          push_cast
          linarith [hcard_le]
      _ = Real.exp (Real.log B.k * (6 * eps B.k ^ ((1 : ℝ) / 4) * B.k)) := by
          rw [Real.rpow_def_of_pos hkpos]; ring_nf
      _ = (2 : ℝ) ^ (-okFun74 B.k) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1
          unfold okFun74
          have hlog2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          field_simp
  rw [Finset.prod_inv_distrib] at hchain
  have hprodbeta_pos : 0 < ∏ i ∈ Sfs \ SSfs, B.beta i := Finset.prod_pos hbeta_pos
  have h2pos : 0 < (2 : ℝ) ^ (-okFun74 B.k) := Real.rpow_pos_of_pos (by norm_num) _
  have hflip := (inv_le_comm₀ hprodbeta_pos h2pos).mp hchain
  have heq : ((2 : ℝ) ^ (-okFun74 B.k))⁻¹ = (2 : ℝ) ^ (okFun74 B.k) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  rwa [heq] at hflip

end Book

end CGMS

end X74Immoderate

/-!
### `X_7_4`'s "moderate steps" bound

Lean counterpart of the second `finally`-block inside Isabelle's `X_7_4` (`Bounding_X.thy`
lines 725–760, labelled `B`): `bigbeta ^ card(dboost_star) ≤ ∏i∈dboost_star, beta i`, via the
weighted AM-GM inequality (`Real.geom_mean_le_arith_mean_weighted`, matching Isabelle's
`arith_geom_mean`).
-/

section X74Moderate

namespace CGMS

namespace Book

variable (B : Book)

/-- **`X_7_4`'s "moderate steps" bound**: `bigbeta ^ card(dboost_star)
≤ ∏i∈dboost_star, beta i`. Lean counterpart of Isabelle's local fact
`B` inside `X_7_4`'s proof (`Bounding_X.thy` lines 725–760). -/
theorem x74_moderate_bound (big53 : BigRed53 B.μ B.l) :
    B.bigbeta ^ B.finite_dboostStar.toFinset.card ≤
      ∏ i ∈ B.finite_dboostStar.toFinset, B.beta i := by
  set SSfs := B.finite_dboostStar.toFinset with hSSfsdef
  rcases SSfs.eq_empty_or_nonempty with hSSempty | hSSne
  · simp [hSSempty]
  · have hcardR : (0 : ℝ) < (SSfs.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSSne
    have hbeta_pos : ∀ i ∈ SSfs, 0 < B.beta i := fun i hi => by
      rw [hSSfsdef, Set.Finite.mem_toFinset] at hi
      exact B.beta_gt0 (B.dboostStar_subset hi) big53
    have hz : ∀ i ∈ SSfs, (0 : ℝ) ≤ 1 / B.beta i :=
      fun i hi => (one_div_pos.mpr (hbeta_pos i hi)).le
    -- AM-GM: `∏i∈SS, (1/beta i)^(1/|SS|) ≤ (1/|SS|) * ∑i∈SS, 1/beta i`.
    have hAMGM := Real.geom_mean_le_arith_mean_weighted SSfs (fun _ => 1 / (SSfs.card : ℝ))
      (fun i => 1 / B.beta i) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hcardR.ne']) hz
    rw [← Finset.mul_sum] at hAMGM
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hz i hi) _)
      hAMGM SSfs.card
    rw [← Finset.prod_pow] at hpow
    have hLHS_eq : ∏ i ∈ SSfs, ((1 / B.beta i) ^ (1 / (SSfs.card : ℝ))) ^ SSfs.card =
        ∏ i ∈ SSfs, (1 / B.beta i) :=
      Finset.prod_congr rfl fun i hi => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i hi), one_div_mul_cancel hcardR.ne',
          Real.rpow_one]
    rw [hLHS_eq] at hpow
    -- `∏i∈SS, 1/beta i ≤ bigbeta⁻¹ ^ |SS|`.
    have hbigbeta_eq : B.bigbeta⁻¹ = (1 / (SSfs.card : ℝ)) * ∑ i ∈ SSfs, (1 / B.beta i) := by
      unfold bigbeta
      rw [ite_eq_right (Set.nonempty_iff_ne_empty.mp (by
        rw [hSSfsdef, Set.Finite.toFinset_nonempty] at hSSne; exact hSSne)), ← hSSfsdef]
      simp only [one_div, mul_inv, inv_inv]
    rw [← hbigbeta_eq] at hpow
    simp only [one_div, Finset.prod_inv_distrib] at hpow
    have hprod_pos : 0 < ∏ i ∈ SSfs, B.beta i := Finset.prod_pos hbeta_pos
    have hflip := (inv_le_comm₀ hprod_pos (pow_pos (inv_pos.mpr (B.bigbeta_gt0 big53)) _)).mp hpow
    rwa [inv_pow, inv_inv] at hflip

end Book

end CGMS

end X74Moderate

/-!
### `X_7_4`

Lean counterpart of Isabelle's `X_7_4` (`Bounding_X.thy` lines 678–773), Lemma 7.4:
`2 powr ok_fun_74 k * bigbeta ^ card(Step_class{dboost_step}) ≤
∏i∈Step_class{dboost_step}, card(Xseq(i+1))/card(Xseq i)`. The proof combines
`x74_immoderate_bound` and `x74_moderate_bound` (the two `finally` blocks Isabelle labels `A` and
`B`) via the monotonicity of `pow` on `bigbeta`, `Finset.prod_union` with
`sdiff_union_of_subset` (Isabelle's `prod.subset_diff`), and `beta_eq_ratio`.
-/

section X74

namespace CGMS

namespace Book

variable (B : Book)

/-- **`X_7_4`**: `2 ^ ok_fun_74 k * bigbeta ^ card(Step_class{dboost_step}) ≤
∏i∈Step_class{dboost_step}, card(Xseq(i+1))/card(Xseq i)`. Lean counterpart of Isabelle's `X_7_4`
(`Bounding_X.thy` lines 678–773), Lemma 7.4. -/
theorem prod_card_xSeq_ratio_dboostSteps_ge (big : BigX74 B.μ B.l) :
    (2 : ℝ) ^ (okFun74 B.k) * B.bigbeta ^ B.stepClass_dboostStep_finite.toFinset.card ≤
      ∏ i ∈ B.stepClass_dboostStep_finite.toFinset,
        ((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card := by
  obtain ⟨big75, big53⟩ := big
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set SSfs := B.finite_dboostStar.toFinset with hSSfsdef
  have hSSsub : SSfs ⊆ Sfs := fun i hi => by
    rw [hSSfsdef, Set.Finite.mem_toFinset] at hi
    rw [hSfsdef, Set.Finite.mem_toFinset]
    exact B.dboostStar_subset hi
  have hmono : B.bigbeta ^ Sfs.card ≤ B.bigbeta ^ SSfs.card :=
    pow_le_pow_of_le_one (B.bigbeta_gt0 big53).le (B.bigbeta_less1 big53).le
      (Finset.card_le_card hSSsub)
  have hprod_mul_ge : (2 : ℝ) ^ (okFun74 B.k) * B.bigbeta ^ SSfs.card ≤
      (∏ i ∈ Sfs \ SSfs, B.beta i) * (∏ i ∈ SSfs, B.beta i) :=
    mul_le_mul (B.x74_immoderate_bound big53 big75) (B.x74_moderate_bound big53)
      (pow_nonneg B.bigbeta_ge0 _) (Finset.prod_nonneg (fun i _ => B.beta_ge0 i))
  have hprod_eq : ∏ i ∈ Sfs, B.beta i =
      ∏ i ∈ Sfs, ((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card :=
    Finset.prod_congr rfl fun i hi => B.beta_eq_ratio (by
      rwa [hSfsdef, Set.Finite.mem_toFinset] at hi)
  calc (2 : ℝ) ^ (okFun74 B.k) * B.bigbeta ^ Sfs.card
      ≤ (2 : ℝ) ^ (okFun74 B.k) * B.bigbeta ^ SSfs.card :=
        mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (by norm_num) _)
    _ ≤ (∏ i ∈ Sfs \ SSfs, B.beta i) * (∏ i ∈ SSfs, B.beta i) := hprod_mul_ge
    _ = ∏ i ∈ Sfs, B.beta i := by
        rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hSSsub]
    _ = _ := hprod_eq

end Book

end CGMS

end X74

/-!
### `X_26_and_28`

Lean counterpart of Isabelle's `X_26_and_28` (`Bounding_X.thy` lines 486–521): the combination of
`sum_hgt_diff_odd_le` and `le_sum_hgt_diff_bblueSteps` into a single `∧`, the main preliminary to
Lemma 7.5. This is a thin wrapper,
since both halves are already proved as standalone facts.
-/

section X2628

namespace CGMS

namespace Book

variable (B : Book)

/-- **`X_26_and_28`**: `∑i<halted_point, odd i, hgt(pseq(i+1))-hgt
(pseq(i-1)) ≤ ok_fun_26 k` and `ok_fun_28 k ≤ ∑i∈Step_class{bblue_
step}, hgt(pseq(i+1))-hgt(pseq(i-1))`. Lean counterpart of Isabelle's
`X_26_and_28` (`Bounding_X.thy` lines 486–521). -/
theorem sum_hgt_diff_bounds (big : BigX75 B.μ B.l) :
    (∑ i ∈ (Finset.range B.haltedPoint).filter (fun i => ¬ Even i),
        ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) ≤ okFun26 B.k) ∧
      okFun28 B.k ≤ ∑ i ∈ B.stepClass_bblueStep_finite.toFinset,
        ((B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ)) := by
  have hforall := big.2.2.2
  have hhub : BigHeightUpperBound B.k := (hforall B.k B.l_le_k).1
  exact ⟨B.sum_hgt_diff_odd_le hhub, B.le_sum_hgt_diff_bblueSteps big⟩

end Book

end CGMS

end X2628

/-!
### `X_7_10`'s partition/sum-difference facts

Lean counterpart of the `RS_eq`/sum-splitting block inside Isabelle's `X_7_10` (`Bounding_X.thy`
lines 1006–1020): `Step_class{red_step} ∪ Step_class{dboost_step} =
{i<halted_point | odd i} \ Step_class{bblue_step}`, and the corresponding sum-difference
identity.
-/

section X710Setup

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Step_class{red_step} ∪ Step_class{dboost_step} = {i<halted_
point | odd i} \ Step_class{bblue_step}`** (as `Finset`s). Lean
counterpart of Isabelle's `RS_eq` (`Bounding_X.thy` lines 1013–1015).
-/
theorem x710_RS_eq_OddSdiffB :
    B.redSteps B.haltedPoint ∪ B.stepClass_dboostStep_finite.toFinset =
      (Finset.range B.haltedPoint).filter (fun i => ¬ Even i) \
        B.stepClass_bblueStep_finite.toFinset := by
  have hunion := B.x75_partition_union
  have hdisj := B.x75_disjoint_B_RS
  ext i
  rw [Finset.mem_sdiff]
  constructor
  · intro hi
    refine ⟨hunion ▸ Finset.mem_union_right _ hi, ?_⟩
    exact Finset.disjoint_right.mp hdisj hi
  · rintro ⟨hi, hnotB⟩
    rw [← hunion, Finset.mem_union] at hi
    tauto

/-- **Sum-difference over the `RS_eq` split**: `∑i∈Step_class{red_
step}∪Step_class{dboost_step}, f i = ∑i∈{i<halted_point|odd i}, f i -
∑i∈Step_class{bblue_step}, f i`. Lean counterpart of the `sum_diff`
step inside Isabelle's `X_7_10` (`Bounding_X.thy` line 1017). -/
theorem x710_sum_diff (f : ℕ → ℝ) :
    ∑ i ∈ B.redSteps B.haltedPoint ∪ B.stepClass_dboostStep_finite.toFinset, f i =
      (∑ i ∈ (Finset.range B.haltedPoint).filter (fun i => ¬ Even i), f i) -
        ∑ i ∈ B.stepClass_bblueStep_finite.toFinset, f i := by
  rw [B.x710_RS_eq_OddSdiffB]
  have hBsubOdd : B.stepClass_bblueStep_finite.toFinset ⊆
      (Finset.range B.haltedPoint).filter (fun i => ¬ Even i) := by
    have hunion := B.x75_partition_union
    intro i hi
    rw [← hunion, Finset.mem_union]
    exact Or.inl hi
  have hsplit : (Finset.range B.haltedPoint).filter (fun i => ¬ Even i) =
      B.stepClass_bblueStep_finite.toFinset ∪
        ((Finset.range B.haltedPoint).filter (fun i => ¬ Even i) \
          B.stepClass_bblueStep_finite.toFinset) :=
    (Finset.union_sdiff_of_subset hBsubOdd).symm
  have hdisj : Disjoint B.stepClass_bblueStep_finite.toFinset
      ((Finset.range B.haltedPoint).filter (fun i => ¬ Even i) \
        B.stepClass_bblueStep_finite.toFinset) := Finset.disjoint_sdiff
  have hsum_split : ∑ i ∈ (Finset.range B.haltedPoint).filter (fun i => ¬ Even i), f i =
      (∑ i ∈ B.stepClass_bblueStep_finite.toFinset, f i) +
        ∑ i ∈ (Finset.range B.haltedPoint).filter (fun i => ¬ Even i) \
          B.stepClass_bblueStep_finite.toFinset, f i := by
    conv_lhs => rw [hsplit]
    exact Finset.sum_union hdisj
  linarith [hsum_split]

end Book

end CGMS

end X710Setup

/-!
### `X_7_10`'s pointwise (`C`-refined) bounds

Lean counterpart of the `sum_mono` block inside Isabelle's `X_7_10` (`Bounding_X.thy` lines
1046–1078): the height-jump set `C := {i | h(i-1) + ε^(-1/4) ≤ h i}` (Isabelle's local
`defines "C ≡ ..."`), and the pointwise bound at each
`i ∈ Step_class{red_step} ∪ Step_class{dboost_step}`, refined by whether `i ∈ C`.
-/

section X710Pointwise

namespace CGMS

namespace Book

variable (B : Book)

/-- **`C`** (`X_7_10`'s height-jump condition): `h(i-1) + ε^(-1/4) ≤ h
i`, where `h i := hgt(pseq i)`. Lean counterpart of Isabelle's local
`defines "C ≡ {i. h i ≥ h (i-1) + ε powr (-1/4)}"` (`Bounding_X.thy`
line 1006). -/
@[expose] def CProp710 (B : Book) (i : ℕ) : Prop :=
  (B.hgt (B.pseq (i - 1)) : ℝ) + eps B.k ^ ((-1 : ℝ) / 4) ≤ (B.hgt (B.pseq i) : ℝ)

/-- **Pointwise bound at `i ∈ Step_class{red_step} ∩ C`**: `ε^(-1/4) -
2 ≤ hgt(pseq(i+1)) - hgt(pseq(i-1))`. Lean counterpart of the `True`
case inside Isabelle's `X_7_10` `sum_mono` block (`Bounding_X.thy`
lines 1061–1065). -/
theorem x710_pointwise_R_C {i : ℕ} (hiR : i ∈ B.StepClass {StepKind.redStep})
    (hiC : B.CProp710 i) (hk16 : 16 ≤ B.k) :
    eps B.k ^ ((-1 : ℝ) / 4) - 2 ≤ (B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ) := by
  have hred := B.hgt_succ_ge_of_redStep hiR hk16
  have hred' : (B.hgt (B.pseq i) : ℝ) - 2 ≤ (B.hgt (B.pseq (i + 1)) : ℝ) := by
    have : (B.hgt (B.pseq i) : ℤ) - 2 ≤ (B.hgt (B.pseq (i + 1)) : ℤ) := by omega
    exact_mod_cast this
  unfold CProp710 at hiC
  linarith [hiC, hred']

/-- **Pointwise bound at `i ∈ Step_class{dboost_step} ∩ C`**:
`ε^(-1/4) ≤ hgt(pseq(i+1)) - hgt(pseq(i-1))`. Lean counterpart of the
`True` sub-case inside Isabelle's `X_7_10` `sum_mono` block
(`Bounding_X.thy` lines 1070–1075). -/
theorem x710_pointwise_S_C {i : ℕ} (hiS : i ∈ B.StepClass {StepKind.dboostStep})
    (hiC : B.CProp710 i) (big : BigRed53 B.μ B.l) :
    eps B.k ^ ((-1 : ℝ) / 4) ≤ (B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ) := by
  have hmono := B.y_6_5_dbooSt hiS big
  have hmono' : (B.hgt (B.pseq i) : ℝ) ≤ (B.hgt (B.pseq (i + 1)) : ℝ) := by exact_mod_cast hmono
  unfold CProp710 at hiC
  linarith [hiC, hmono']

/-- **Pointwise bound at `i ∈ Step_class{dboost_step}`** (`C`-free):
`0 ≤ hgt(pseq(i+1)) - hgt(pseq(i-1))`. Lean counterpart of Isabelle's `h_ge_0_if_S`
(`Bounding_X.thy` lines 1033–1044). -/
theorem x710_pointwise_S_nonneg {i : ℕ} (hiS : i ∈ B.StepClass {StepKind.dboostStep})
    (big : BigRed53 B.μ B.l) :
    (0 : ℝ) ≤ (B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ) := by
  have hmono1 := (B.pos_and_hgt_pred_le
    (B.mem_stepClass_iff.mpr (Or.inr (Or.inr (B.mem_stepClass_iff.mp hiS))))).2
  have hgt_mono1 : (B.hgt (B.pseq (i - 1)) : ℝ) ≤ (B.hgt (B.pseq i) : ℝ) := by exact_mod_cast hmono1
  have hgt_mono2 : (B.hgt (B.pseq i) : ℝ) ≤ (B.hgt (B.pseq (i + 1)) : ℝ) := by
    exact_mod_cast B.y_6_5_dbooSt hiS big
  linarith

end Book

end CGMS

end X710Pointwise

/-!
### `X_7_10` (Lemma 7.10)

Lean counterpart of Isabelle's `X_7_10` (`Bounding_X.thy` lines 1002–1090), Lemma 7.10:
`card((Step_class{red_step}∪Step_class{dboost_step}) ∩ C) ≤ 3·ε^(1/4)·k`, where
`C := {i | hgt(pseq(i-1)) + ε^(-1/4) ≤ hgt(pseq i)}`. The proof combines `x710_sum_diff` and
`sum_hgt_diff_bounds` (bounding `∑_{R∪S} h(Suc i)-h(i-1)` by `ok_fun_26 k - ok_fun_28 k ≤ k`) with
the
`C`-refined pointwise bounds `x710_pointwise_R_C`, `x710_pointwise_S_C` and
`x710_pointwise_S_nonneg`, following the same `filter`-split/`sum_le_sum`/final-algebra
architecture as the proof of `X_7_5`.
-/

section X710

namespace CGMS

/-- **`Big_X_7_10 μ l`**: the combined size threshold `X_7_10` needs.
Lean counterpart of Isabelle's `Big_X_7_10` (`Bounding_X.thy` line
993). -/
@[expose] def BigX710 (μ : ℝ) (l : ℕ) : Prop := BigX75 μ l ∧ BigRed53 μ l

namespace Book

variable (B : Book)

open Classical in
/-- **`X_7_10`**: `card((Step_class{red_step}∪Step_class{dboost_step}) ∩ C) ≤ 3·ε^(1/4)·k`,
where `C := {i | hgt(pseq(i-1)) + ε^(-1/4) ≤ hgt(pseq i)}`. Lean counterpart of Isabelle's
`X_7_10` (`Bounding_X.thy` lines 1002–1090), Lemma 7.10. -/
theorem card_steps_inter_hgtJump_le (big : BigX710 B.μ B.l) :
    (((B.redSteps B.haltedPoint ∪ B.stepClass_dboostStep_finite.toFinset).filter
        (fun i => B.CProp710 i)).card : ℝ) ≤ 3 * eps B.k ^ ((1 : ℝ) / 4) * B.k := by
  classical
  set Rfs := B.redSteps B.haltedPoint with hRfsdef
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set f : ℕ → ℝ := fun i => (B.hgt (B.pseq (i + 1)) : ℝ) - (B.hgt (B.pseq (i - 1)) : ℝ) with hfdef
  have hbig75 : BigX75 B.μ B.l := big.1
  have hbigR53 : BigRed53 B.μ B.l := big.2
  have hbigK16 : 16 ≤ B.k := (hbig75.2.2.2 B.k B.l_le_k).2.1
  have hRmem : ∀ i, i ∈ Rfs ↔ i ∈ B.StepClass {StepKind.redStep} := by
    intro i; rw [hRfsdef, B.stepClass_redStep_eq, Finset.mem_coe]
  have hSmem : ∀ i, i ∈ Sfs ↔ i ∈ B.StepClass {StepKind.dboostStep} := by
    intro i; rw [hSfsdef, Set.Finite.mem_toFinset]
  have key : ∀ (T : Finset ℕ) (c : ℝ), (∀ i ∈ T, c ≤ f i) → c * T.card ≤ ∑ i ∈ T, f i :=
    fun T c h => by
      rw [mul_comm, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum T f c h
  -- Split `Rfs`/`Sfs` by membership in `C`, with a sum bound on each of the four pieces.
  set RfsC := Rfs.filter (fun i => B.CProp710 i) with hRfsCdef
  set RfsNC := Rfs.filter (fun i => ¬ B.CProp710 i) with hRfsNCdef
  set SfsC := Sfs.filter (fun i => B.CProp710 i) with hSfsCdef
  set SfsNC := Sfs.filter (fun i => ¬ B.CProp710 i) with hSfsNCdef
  have hRC_sum : (eps B.k ^ ((-1 : ℝ) / 4) - 2) * RfsC.card ≤ ∑ i ∈ RfsC, f i :=
    key _ _ fun i hi => by
      rw [hRfsCdef, Finset.mem_filter] at hi
      exact B.x710_pointwise_R_C ((hRmem i).mp hi.1) hi.2 hbigK16
  have hRNC_sum : (-2 : ℝ) * RfsNC.card ≤ ∑ i ∈ RfsNC, f i :=
    key _ _ fun i hi => by
      rw [hRfsNCdef, Finset.mem_filter] at hi
      exact B.x75_pointwise_R ((hRmem i).mp hi.1) hbigK16
  have hSC_sum : eps B.k ^ ((-1 : ℝ) / 4) * SfsC.card ≤ ∑ i ∈ SfsC, f i :=
    key _ _ fun i hi => by
      rw [hSfsCdef, Finset.mem_filter] at hi
      exact B.x710_pointwise_S_C ((hSmem i).mp hi.1) hi.2 hbigR53
  have hSNC_sum : (0 : ℝ) ≤ ∑ i ∈ SfsNC, f i :=
    Finset.sum_nonneg fun i hi => by
      rw [hSfsNCdef, Finset.mem_filter] at hi
      exact B.x710_pointwise_S_nonneg ((hSmem i).mp hi.1) hbigR53
  have hR_sum_split : ∑ i ∈ Rfs, f i = ∑ i ∈ RfsC, f i + ∑ i ∈ RfsNC, f i :=
    (Finset.sum_filter_add_sum_filter_not Rfs _ f).symm
  have hS_sum_split : ∑ i ∈ Sfs, f i = ∑ i ∈ SfsC, f i + ∑ i ∈ SfsNC, f i :=
    (Finset.sum_filter_add_sum_filter_not Sfs _ f).symm
  have hRcard : (Rfs.card : ℝ) = (RfsC.card : ℝ) + (RfsNC.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Rfs) (B.CProp710 ·)).symm
  have hRS_disj : Disjoint Rfs Sfs := B.x75_disjoint_R_S
  have hRS_sum_split : ∑ i ∈ Rfs ∪ Sfs, f i = ∑ i ∈ Rfs, f i + ∑ i ∈ Sfs, f i :=
    Finset.sum_union hRS_disj
  have hRS_bound : eps B.k ^ ((-1 : ℝ) / 4) * (RfsC.card + SfsC.card) - 2 * Rfs.card ≤
      ∑ i ∈ Rfs ∪ Sfs, f i := by
    rw [hRS_sum_split, hR_sum_split, hS_sum_split, hRcard]
    nlinarith [hRC_sum, hRNC_sum, hSC_sum, hSNC_sum]
  -- `Cfs.card = RfsC.card + SfsC.card`.
  have hCfs_card : (((Rfs ∪ Sfs).filter (fun i => B.CProp710 i)).card : ℝ) =
      (RfsC.card : ℝ) + (SfsC.card : ℝ) := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    · push_cast; rfl
    · exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hRS_disj)
  -- `∑_{Rfs∪Sfs} f ≤ ok_fun_26 k - ok_fun_28 k` (via `x710_sum_diff`+`sum_hgt_diff_bounds`).
  have h2628 := B.sum_hgt_diff_bounds hbig75
  have hsumdiff := B.x710_sum_diff f
  have hupper : ∑ i ∈ Rfs ∪ Sfs, f i ≤ okFun26 B.k - okFun28 B.k := by
    rw [← hRfsdef, ← hSfsdef] at hsumdiff
    rw [hsumdiff]
    linarith [h2628.1, h2628.2]
  have hok : okFun26 B.k - okFun28 B.k ≤ B.k := (hbig75.2.2.2 B.k B.l_le_k).2.2
  have hRlt : Rfs.card < B.k := by
    have h := B.red_step_limit
    rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
    rw [hRfsdef]; exact h
  have hRltR : (Rfs.card : ℝ) < (B.k : ℝ) := by exact_mod_cast hRlt
  -- Final algebra: `ε^(-1/4)·Cfs.card ≤ 3k`, then multiply by `ε^(1/4)`.
  have := le_mul_eps_of_eps_inv_mul_le B.toNoCliques.k_pos
    (a := (RfsC.card : ℝ) + SfsC.card) (c := 3 * B.k) (by nlinarith [hRS_bound, hupper, hok, hRltR])
  rw [hCfs_card]
  linarith

end Book

end CGMS

end X710
