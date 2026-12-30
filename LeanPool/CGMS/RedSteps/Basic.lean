/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.BigBlueSteps.GoodBook
public import LeanPool.CGMS.Book.Termination
import LeanPool.CGMS.BigBlueSteps.StepLimit
import LeanPool.CGMS.Ramsey.BiasedLowerBound
import LeanPool.CGMS.Ramsey.Bounds
import LeanPool.CGMS.ForMathlib.Analysis

/-!
# Counting steps, and the bigness conditions for the red-step lemmas

This file contains the preliminaries for Section 5 of the paper, which studies the red steps of
the book algorithm. We first count the steps of each kind: the number of red steps below any index
`r` equals `|Aseq r|`, so there are fewer than `k` red steps (`red_step_limit`), and the numbers of
big blue steps and density-boost steps together are less than `l` (`bblue_dboost_step_limit`).
We then record structural facts about the central vertex `cvx i` chosen at step `i` (its
blue-neighbourhood in `X` is small and its red-neighbourhood large, `card_cvx_Neighbours`), and
define `beta i`, the fraction of `Xseq i` blue-adjacent to `cvx i`.

The second half of the file establishes the "bigness" conditions on `l` required by later results:
`BigRed56Ramsey`, `BigRed56` (with the Ramsey-number estimate `ramseyNumber_ceil_rpow_ge_pow_mul`),
`BigRed54`, `BigRed51`
and `BigRed53`. Each is shown to hold for all sufficiently large `l`, using explicit estimates in
place of Isabelle's `real_asymp` tactic.

This file translates part of the Isabelle theories `Book.thy` (lines 655–1189) and
`Red_Steps.thy` (lines 109–853) from L. C. Paulson's AFP entry *An Exponential Improvement for
Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.red_step_limit`: there are fewer than `k` red steps.
* `CGMS.Book.bblue_dboost_step_limit`: there are fewer than `l` big blue and density-boost steps
  together.
* `CGMS.Book.cvx`: the central vertex chosen at step `i`.
* `CGMS.Book.card_cvx_Neighbours`: the size of the neighbourhoods of the central vertex.
* `CGMS.Book.beta`: the fraction of `Xseq i` blue-adjacent to the central vertex.
* `CGMS.red_5_6_ramsey`: a lower bound `exp(c l^(3/4) ln k) ≤ RN k ⌈l^(3/4)⌉`.
* `CGMS.ramseyNumber_ceil_rpow_ge_pow_mul`: `RN k ⌈l^(3/4)⌉ ≥ k^6 RN k (m_of l)`.
* `CGMS.bigRed56`, `CGMS.bigRed54`, `CGMS.bigRed51`, `CGMS.bigRed53`: the bigness conditions
  hold eventually.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/
public section

/-!
### `red_steps_eq_A`, `red_step_eq_aSeq`, `red_step_limit`

Lean counterpart of Isabelle's `red_steps_eq_A`/`red_step_eq_aSeq`/
`red_step_limit` (`Book.thy` lines 783–834): the number of red steps below any
index `r` equals `card(Aseq r)` — mirroring `BBLUES`/`cardB_ge`'s own
argument for blue steps against `Bseq`, but as an
*equality* against `Aseq` rather than a `bOf l`-scaled inequality,
since a red step always adds exactly one vertex to `A`. Specializing at
`r := halted_point` gives `card(Step_class {red_step}) = card(Aseq
halted_point)`, and `red_step_limit` follows immediately from `cardA_
lt_k`.
-/

section RedStepsEqA

namespace CGMS

namespace Book

variable (B : Book)

open Classical in
/-- **`REDS r`**: the step indices below `r` whose `stepperKind` is
`.redStep`. Lean counterpart of Isabelle's `REDS` (`Book.thy` line
784). -/
noncomputable def redSteps (r : ℕ) : Finset ℕ :=
  (Finset.range r).filter (fun m => B.stepperKind m = .redStep)

/-- **`REDS 0 = ∅`**: there are no step indices below `0`. -/
@[simp] theorem redSteps_zero : B.redSteps 0 = ∅ := by unfold redSteps; simp

/-- **Characterizing `stepperKind n = .redStep`.** Exactly when `(Xseq
n, Yseq n)` hasn't hit `termination_condition`, `n` is odd, `Xseq n` is
not many-bluish, and its central vertex is `reddish`. Lean counterpart
of the case-split Isabelle's proof performs inline against `next_state_
def`/`step_kind_defs`, mirroring `stepperKind_eq_bblueStep_iff`
(in `CGMS.BigBlueSteps.StepLimit`). -/
theorem stepperKind_eq_redStep_iff (i : ℕ) :
    B.stepperKind i = .redStep ↔
      ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) ∧ ¬ Even i ∧
        ¬ B.manyBluish (B.xSeq i) ∧
        B.Reddish (B.xSeq i) (B.ySeq i) (genDensity B.Red (B.xSeq i) (B.ySeq i))
          (B.chooseCentralVx (B.xSeq i) (B.ySeq i)) := by
  change B.stepperKind i = .redStep ↔
      ¬ B.TerminationCondition (B.stepper i).1 (B.stepper i).2.1 ∧ ¬ Even i ∧
        ¬ B.manyBluish (B.stepper i).1 ∧
        B.Reddish (B.stepper i).1 (B.stepper i).2.1
          (genDensity B.Red (B.stepper i).1 (B.stepper i).2.1)
          (B.chooseCentralVx (B.stepper i).1 (B.stepper i).2.1)
  unfold stepperKind
  dsimp only
  split_ifs with hterm heven
  · simp [hterm]
  · simp [hterm, heven]
  · unfold nextStateKind
    dsimp only
    split_ifs with hmb hred
    · simp [hterm, heven, hmb]
    · simp [hterm, heven, hmb, hred]
    · simp [hterm, heven, hmb, hred]

/-- **`red_steps_eq_A`**: `card(REDS n) = card(Aseq n)` for every `n`.
Lean counterpart of Isabelle's `red_steps_eq_A` (`Book.thy` lines
783–821). -/
theorem red_steps_eq_A (n : ℕ) : (B.redSteps n).card = (B.aSeq n).card := by
  induction n with
  | zero =>
    have hR : B.redSteps 0 = ∅ := B.redSteps_zero
    have hA : B.aSeq 0 = ∅ := rfl
    simp [hR, hA]
  | succ m ih =>
    by_cases hred : B.stepperKind m = .redStep
    · obtain ⟨hterm, hodd, hmb, hreddish⟩ := (B.stepperKind_eq_redStep_iff m).mp hred
      set cvx := B.chooseCentralVx (B.xSeq m) (B.ySeq m) with hcvxdef
      have hAseqSucc : B.aSeq (m + 1) = insert cvx (B.aSeq m) := by
        change (B.stepper (m + 1)).2.2.1 = insert cvx (B.stepper m).2.2.1
        conv_lhs => unfold stepper
        dsimp only
        split_ifs with hterm'
        · exact absurd hterm' hterm
        · unfold nextState
          dsimp only
          split_ifs with hmb' hred' <;>
            first
              | rfl
              | exact absurd hmb' hmb
              | exact absurd hreddish hred'
      have hREDSsucc : B.redSteps (m + 1) = insert m (B.redSteps m) := by
        unfold redSteps
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hred]
      have hmnotmem : m ∉ B.redSteps m := by unfold redSteps; simp
      have hvalid := B.validState_stepper m
      have hdisj : Disjoint (B.xSeq m) (B.aSeq m) := hvalid.1.2.1
      have hcvxX : cvx ∈ B.xSeq m := B.chooseCentralVx_mem hterm hmb
      have hcvxnotA : cvx ∉ B.aSeq m := Finset.disjoint_left.mp hdisj hcvxX
      rw [hAseqSucc, hREDSsucc, Finset.card_insert_of_notMem hmnotmem,
        Finset.card_insert_of_notMem hcvxnotA, ih]
    · have hREDSeq : B.redSteps (m + 1) = B.redSteps m := by
        unfold redSteps
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hred]
      have hAseqEq : B.aSeq (m + 1) = B.aSeq m := by
        change (B.stepper (m + 1)).2.2.1 = (B.stepper m).2.2.1
        conv_lhs => unfold stepper
        dsimp only
        split_ifs with hterm' heven'
        · rfl
        · unfold degreeReg
          rfl
        · unfold nextState
          dsimp only
          split_ifs with hmb' hred' <;>
            first
              | rfl
              | exact absurd
                  ((B.stepperKind_eq_redStep_iff m).mpr ⟨hterm', heven', hmb', hred'⟩) hred
      rw [hREDSeq, hAseqEq]
      exact ih

/-- **`Step_class {red_step}` is exactly `redSteps halted_point`** (as a
`Set`, via `Finset` coercion). A building block for `red_step_eq_aSeq`,
mirroring `bblue_step_limit`'s own `s = ↑(BBLUES(N+1))` identification. -/
theorem stepClass_redStep_eq : B.StepClass {StepKind.redStep} = ↑(B.redSteps B.haltedPoint) := by
  ext m
  simp only [mem_stepClass_iff, Set.mem_singleton_iff, redSteps, Finset.coe_filter,
      Finset.mem_range,
    Set.mem_ofPred_eq]
  constructor
  · intro hm
    refine ⟨(B.haltedPoint_minimal' m).mp ?_, hm⟩
    rw [hm]; decide
  · exact fun hm => hm.2

/-- **`red_step_eq_aSeq`**: `card(Step_class {red_step}) = card(Aseq
halted_point)`. Lean counterpart of Isabelle's `red_step_eq_Aseq`
(`Book.thy` lines 823–831). -/
theorem red_step_eq_aSeq :
    (B.StepClass {StepKind.redStep}).ncard = (B.aSeq B.haltedPoint).card := by
  rw [B.stepClass_redStep_eq, Set.ncard_coe_finset, B.red_steps_eq_A B.haltedPoint]

/-- **`red_step_limit`**: `card(Step_class {red_step}) < k`. Lean
counterpart of Isabelle's `red_step_limit` (`Book.thy` lines 833–834). -/
theorem red_step_limit : (B.StepClass {StepKind.redStep}).ncard < B.k := by
  rw [B.red_step_eq_aSeq]
  exact B.cardA_lt_k (B.validState_stepper B.haltedPoint)

end Book

end CGMS

end RedStepsEqA

/-!
### `bblue_dboost_step_limit`

Lean counterpart of Isabelle's `bblue_dboost_step_limit` (`Book.thy`
lines 836–937): `card(Step_class {bblue_step}) + card(Step_class {dboost_step})
< l`.
-/

section BblueDboostStepLimit

namespace CGMS

namespace Book

variable (B : Book)

open Classical in
/-- **`BDB r`**: the step indices below `r` whose `stepperKind` is
`.bblueStep` or `.dboostStep`. Lean counterpart of Isabelle's `BDB`
(`Book.thy` line 840). -/
noncomputable def bblueDboostSteps (r : ℕ) : Finset ℕ :=
  (Finset.range r).filter (fun m => B.stepperKind m = .bblueStep ∨ B.stepperKind m = .dboostStep)

/-- **`BDB 0 = ∅`**: there are no step indices below `0`. -/
@[simp] theorem bblueDboostSteps_zero : B.bblueDboostSteps 0 = ∅ := by unfold bblueDboostSteps; simp

/-- **Characterizing `stepperKind n = .dboostStep`.** Exactly when `(Xseq
n, Yseq n)` hasn't hit `termination_condition`, `n` is odd, `Xseq n` is
not many-bluish, and its central vertex is *not* `reddish`. Lean
counterpart of the case-split Isabelle's proof performs inline against
`next_state_def`/`step_kind_defs`, mirroring `stepperKind_eq_redStep_
iff`. -/
theorem stepperKind_eq_dboostStep_iff (i : ℕ) :
    B.stepperKind i = .dboostStep ↔
      ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) ∧ ¬ Even i ∧
        ¬ B.manyBluish (B.xSeq i) ∧
        ¬ B.Reddish (B.xSeq i) (B.ySeq i) (genDensity B.Red (B.xSeq i) (B.ySeq i))
          (B.chooseCentralVx (B.xSeq i) (B.ySeq i)) := by
  change B.stepperKind i = .dboostStep ↔
      ¬ B.TerminationCondition (B.stepper i).1 (B.stepper i).2.1 ∧ ¬ Even i ∧
        ¬ B.manyBluish (B.stepper i).1 ∧
        ¬ B.Reddish (B.stepper i).1 (B.stepper i).2.1
          (genDensity B.Red (B.stepper i).1 (B.stepper i).2.1)
          (B.chooseCentralVx (B.stepper i).1 (B.stepper i).2.1)
  unfold stepperKind
  dsimp only
  split_ifs with hterm heven
  · simp [hterm]
  · simp [hterm, heven]
  · unfold nextStateKind
    dsimp only
    split_ifs with hmb hred
    · simp [hterm, heven, hmb]
    · simp [hterm, heven, hmb, hred]
    · simp [hterm, heven, hmb, hred]

/-- **`card(BDB n) ≤ card(Bseq n)`** for every `n`. Lean counterpart of
Isabelle's `*` (the inner induction of `bblue_dboost_step_limit`,
`Book.thy` lines 841–916). -/
theorem cardBDB_le_cardBseq (n : ℕ) : (B.bblueDboostSteps n).card ≤ (B.bSeq n).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hbd : B.stepperKind m = .bblueStep ∨ B.stepperKind m = .dboostStep
    · have hBDBsucc : B.bblueDboostSteps (m + 1) = insert m (B.bblueDboostSteps m) := by
        unfold bblueDboostSteps
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hbd]
      have hmnotmem : m ∉ B.bblueDboostSteps m := by unfold bblueDboostSteps; simp
      have hgrow : (B.bSeq m).card + 1 ≤ (B.bSeq (m + 1)).card := by
        rcases hbd with hbb | hdb
        · obtain ⟨hterm, hodd, hmanyb⟩ := (B.stepperKind_eq_bblueStep_iff m).mp hbb
          set S := (B.chooseBlueBook (B.xSeq m)).1 with hSdef
          have hBseqSucc : B.bSeq (m + 1) = B.bSeq m ∪ S := by
            change (B.stepper (m + 1)).2.2.2 = (B.stepper m).2.2.2 ∪ S
            conv_lhs => unfold stepper
            dsimp only
            split_ifs with hterm'
            · exact absurd hterm' hterm
            · unfold nextState
              dsimp only
              split_ifs with hmb' <;>
                first
                  | rfl
                  | exact absurd hmanyb hmb'
          obtain ⟨x, -, hgood⟩ := B.ex_nonempty_blue_book hmanyb
          have h1 : 1 ≤ B.bestBlueBookCard (B.xSeq m) := by
            simpa using B.card_le_bestBlueBookCard hgood
          have hSpos : 0 < S.card := by rw [(B.chooseBlueBook_spec (B.xSeq m)).2]; omega
          have hdisj : Disjoint (B.bSeq m) S :=
            (B.validState_stepper m).1.2.2.1.symm.mono_right
              (B.chooseBlueBook_spec (B.xSeq m)).1.2.1
          rw [hBseqSucc, Finset.card_union_of_disjoint hdisj]
          omega
        · obtain ⟨hterm, hodd, hmb, hnred⟩ := (B.stepperKind_eq_dboostStep_iff m).mp hdb
          set cvx := B.chooseCentralVx (B.xSeq m) (B.ySeq m) with hcvxdef
          have hBseqSucc : B.bSeq (m + 1) = insert cvx (B.bSeq m) := by
            change (B.stepper (m + 1)).2.2.2 = insert cvx (B.stepper m).2.2.2
            conv_lhs => unfold stepper
            dsimp only
            split_ifs with hterm'
            · exact absurd hterm' hterm
            · unfold nextState
              dsimp only
              split_ifs with hmb' hred' <;>
                first
                  | rfl
                  | exact absurd hmb' hmb
                  | exact absurd hred' hnred
          have hcvxX : cvx ∈ B.xSeq m := B.chooseCentralVx_mem hterm hmb
          have hcvxnotB : cvx ∉ B.bSeq m :=
            Finset.disjoint_left.mp (B.validState_stepper m).1.2.2.1 hcvxX
          rw [hBseqSucc, Finset.card_insert_of_notMem hcvxnotB]
      rw [hBDBsucc, Finset.card_insert_of_notMem hmnotmem]
      omega
    · have hBDBeq : B.bblueDboostSteps (m + 1) = B.bblueDboostSteps m := by
        unfold bblueDboostSteps
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hbd]
      rw [hBDBeq]
      exact ih.trans (Finset.card_le_card (B.bSeq_subset_succ m))

/-- **`card(BDB n) < l`** for every `n`. Lean counterpart of Isabelle's
`less_l` (`Book.thy` line 917). -/
theorem cardBDB_lt_l (n : ℕ) : (B.bblueDboostSteps n).card < B.l := by
  have h1 := B.cardBDB_le_cardBseq n
  have h2 : (B.bSeq n).card < B.l := B.cardBs_lt_l (B.validState_stepper n)
  omega

/-- **`card(Step_class {bblue_step, dboost_step}) < l`.** Lean
counterpart of the closing argument of Isabelle's `bblue_dboost_step_
limit` (`Book.thy` lines 917–937), simplified to the same by-
contradiction route as `bblue_step_limit`, rather than
Isabelle's `Union_incseq_finite`/`eventually_sequentially` detour. -/
theorem stepClass_bblueDboost_finite :
    (B.StepClass {StepKind.bblueStep, .dboostStep}).Finite := by
  by_contra hinf
  obtain ⟨t, htsub, htfin, htcard⟩ := (Set.not_finite.mp hinf).exists_subset_ncard_eq B.l
  obtain ⟨N, hN⟩ := htfin.bddAbove
  have ht_sub_bblueDboostSteps : t ⊆ ↑(B.bblueDboostSteps (N + 1)) := by
    intro m hmt
    have hms := htsub hmt
    unfold bblueDboostSteps
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨Nat.lt_succ_of_le (hN hmt), B.mem_stepClass_iff.mp hms⟩
  have hcardle : t.ncard ≤ (B.bblueDboostSteps (N + 1)).card := by
    have h := Set.ncard_le_ncard ht_sub_bblueDboostSteps (B.bblueDboostSteps (N + 1)).finite_toSet
    rwa [Set.ncard_coe_finset] at h
  rw [htcard] at hcardle
  have hlt := B.cardBDB_lt_l (N + 1)
  omega

theorem card_stepClass_bblueDboost_lt_l :
    (B.StepClass {StepKind.bblueStep, .dboostStep}).ncard < B.l := by
  obtain ⟨N, hN⟩ := B.stepClass_bblueDboost_finite.bddAbove
  have hs_eq : B.StepClass {StepKind.bblueStep, .dboostStep} = ↑(B.bblueDboostSteps (N + 1)) := by
    ext m
    unfold bblueDboostSteps
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, mem_stepClass_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hm
      exact ⟨Nat.lt_succ_of_le (hN hm), hm⟩
    · intro hm
      exact hm.2
  rw [hs_eq, Set.ncard_coe_finset]
  exact B.cardBDB_lt_l (N + 1)

/-- **`bblue_dboost_step_limit`**: `card(Step_class {bblue_step}) +
card(Step_class {dboost_step}) < l`. Lean counterpart of Isabelle's
`bblue_dboost_step_limit` (`Book.thy` lines 836–937). The `Big_Blue_4_1`
hypothesis of the Isabelle statement (used there via `Blue_4_1` for the numeric `S ≠ ∅`
bound) is not needed: this Lean proof gets that bound qualitatively for free from
`ex_nonempty_blue_book`. -/
theorem bblue_dboost_step_limit :
    (B.StepClass {StepKind.bblueStep}).ncard + (B.StepClass {StepKind.dboostStep}).ncard < B.l := by
  have hlt := B.card_stepClass_bblueDboost_lt_l
  have hunion : B.StepClass {StepKind.bblueStep, .dboostStep} =
      B.StepClass {StepKind.bblueStep} ∪ B.StepClass {StepKind.dboostStep} := by
    ext m
    simp only [mem_stepClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  have hfinUnion :
      (B.StepClass {StepKind.bblueStep} ∪ B.StepClass {StepKind.dboostStep}).Finite := by
    rw [← hunion]; exact B.stepClass_bblueDboost_finite
  have hfinB : (B.StepClass {StepKind.bblueStep}).Finite := hfinUnion.subset Set.subset_union_left
  have hfinD : (B.StepClass {StepKind.dboostStep}).Finite := hfinUnion.subset Set.subset_union_right
  have hdisj : Disjoint (B.StepClass {StepKind.bblueStep}) (B.StepClass {StepKind.dboostStep}) := by
    rw [Set.disjoint_left]
    intro m hm1 hm2
    have h1 : B.stepperKind m = .bblueStep := (B.mem_stepClass_singleton_iff .bblueStep m).mp hm1
    have h2 : B.stepperKind m = .dboostStep := (B.mem_stepClass_singleton_iff .dboostStep m).mp hm2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hncard : (B.StepClass {StepKind.bblueStep} ∪ B.StepClass {StepKind.dboostStep}).ncard =
      (B.StepClass {StepKind.bblueStep}).ncard + (B.StepClass {StepKind.dboostStep}).ncard :=
    Set.ncard_union_eq hdisj hfinB hfinD
  rw [hunion, hncard] at hlt
  exact hlt

end Book

end CGMS

end BblueDboostStepLimit

/-!
### `card_cvx_Neighbours`

Lean counterpart of Isabelle's `card_cvx_Neighbours` (`Red_Steps.thy`
lines 524–541): at a red or density-boost step, the central vertex's blue-
neighbourhood within `X` is small and its red-neighbourhood is large —
purely structural facts about central vertices.
-/

section CardCvxNeighbours

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`cvx i`**: the central vertex chosen at step `i`. Lean
counterpart of Isabelle's `cvx` (`Book.thy` line 1013, `cvx i ≡ choose_
central_vx (Xseq i, Yseq i, Aseq i, Bseq i)`). -/
@[expose] noncomputable def cvx (i : ℕ) : B.V := B.chooseCentralVx (B.xSeq i) (B.ySeq i)

/-- **`chooseCentralVx X Y` really is central.** Lean counterpart of
the `CentralVertex` half of Isabelle's `ex_best_central_vx`'s witness
(`Book.thy` lines 655–658), extracted as its own fact (mirroring
`chooseCentralVx_mem`, which only extracts the membership half). -/
theorem chooseCentralVx_central {X Y : Finset B.V} (hterm : ¬ B.TerminationCondition X Y)
    (hmanyb : ¬ B.manyBluish X) : B.CentralVertex X (B.chooseCentralVx X Y) :=
  (Classical.epsilon_spec (p := fun x => B.CentralVertex X x ∧
    B.weight X Y x = B.maxCentralVx X Y) (B.ex_best_central_vx hterm hmanyb)).1

/-- **`chooseCentralVx X Y` achieves `maxCentralVx X Y`.** The other half
of `ex_best_central_vx`'s witness (mirroring `chooseCentralVx_central`,
which extracts the `CentralVertex` half). -/
theorem chooseCentralVx_weight_eq_max {X Y : Finset B.V}
    (hterm : ¬ B.TerminationCondition X Y)
    (hmanyb : ¬ B.manyBluish X) :
    B.weight X Y (B.chooseCentralVx X Y) = B.maxCentralVx X Y :=
  (Classical.epsilon_spec (p := fun x => B.CentralVertex X x ∧
    B.weight X Y x = B.maxCentralVx X Y) (B.ex_best_central_vx hterm hmanyb)).2

/-- **Every central vertex's `weight` is at most `maxCentralVx`.** -/
theorem weight_le_max_of_central {X Y : Finset B.V} {x : B.V}
    (hx : B.CentralVertex X x) : B.weight X Y x ≤ B.maxCentralVx X Y := by
  unfold maxCentralVx
  have hmem : B.weight X Y x ∈ (B.centralVertexSet X).image (B.weight X Y) :=
    Finset.mem_image_of_mem _ (B.mem_centralVertexSet.2 hx)
  obtain ⟨m, hm⟩ := Finset.max_of_mem hmem
  rw [hm]
  exact Finset.le_max_of_eq hmem hm

/-- **A red/dboost step's index is not-yet-terminated and not many-
bluish.** A building block for `card_cvx_Neighbours`, case-splitting
`stepperKind_eq_redStep_iff`/`stepperKind_eq_dboostStep_iff`. -/
theorem not_term_not_manyBluish_of_red_dboost {i : ℕ}
    (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep}) :
    ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) ∧ ¬ B.manyBluish (B.xSeq i) := by
  rcases B.mem_stepClass_iff.mp hi with h | h
  · obtain ⟨hnt, -, hmb, -⟩ := (B.stepperKind_eq_redStep_iff i).mp h
    exact ⟨hnt, hmb⟩
  · obtain ⟨hnt, -, hmb, -⟩ := (B.stepperKind_eq_dboostStep_iff i).mp h
    exact ⟨hnt, hmb⟩

/-- **`cvx`'s weight is maximal among central vertices of `X`.** Lean
counterpart of Isabelle's `w_maximal` (the local `have` inside `Red_5_4`,
`Red_Steps.thy` lines 275–276): at a red or density-boost step, no
central vertex of `X` has a larger `weight` than `cvx i` itself. -/
theorem weight_le_weight_cvx {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep})
    {x : B.V} (hx : B.CentralVertex (B.xSeq i) x) :
    B.weight (B.xSeq i) (B.ySeq i) x ≤ B.weight (B.xSeq i) (B.ySeq i) (B.cvx i) := by
  obtain ⟨hnt, hmb⟩ := B.not_term_not_manyBluish_of_red_dboost hi
  unfold cvx
  rw [B.chooseCentralVx_weight_eq_max hnt hmb]
  exact B.weight_le_max_of_central hx

/-- **The red- and blue-neighbour filters of `x` within `X` partition
`X \ {x}`.** A building block for `card_cvx_Neighbours`, from `Blue =
Redᶜ` (`blue_eq_compl_red`). -/
theorem filter_red_union_filter_blue {X : Finset B.V} {x : B.V} :
    X.filter (B.Red.Adj x) ∪ X.filter (B.Blue.Adj x) = X \ {x} := by
  ext y
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro (⟨hyX, hyR⟩ | ⟨hyX, hyB⟩)
    · exact ⟨hyX, fun heq => B.Red.irrefl (heq ▸ hyR)⟩
    · exact ⟨hyX, fun heq => B.Blue.irrefl (heq ▸ hyB)⟩
  · rintro ⟨hyX, hyne⟩
    by_cases hR : B.Red.Adj x y
    · exact Or.inl ⟨hyX, hR⟩
    · refine Or.inr ⟨hyX, ?_⟩
      rw [B.blue_eq_compl_red, SimpleGraph.compl_adj]
      exact ⟨Ne.symm hyne, hR⟩

theorem disjoint_filter_red_filter_blue {X : Finset B.V} {x : B.V} :
    Disjoint (X.filter (B.Red.Adj x)) (X.filter (B.Blue.Adj x)) := by
  rw [Finset.disjoint_left]
  intro y hyR hyB
  have hR := (Finset.mem_filter.mp hyR).2
  have hB := (Finset.mem_filter.mp hyB).2
  rw [B.blue_eq_compl_red, SimpleGraph.compl_adj] at hB
  exact hB.2 hR

/-- **`card_cvx_Neighbours`**: at a red or density-boost step, the
central vertex's blue-neighbourhood within `X` is at most a `μ`-
fraction of `X`, and its red-neighbourhood is at least `(1-μ)·card X -
1`. Lean counterpart of Isabelle's `card_cvx_Neighbours` (`Red_Steps.
thy` lines 524–541). -/
theorem card_cvx_Neighbours {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep}) :
    (((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card : ℝ) ≤ B.μ * (B.xSeq i).card ∧
      (1 - B.μ) * (B.xSeq i).card - 1 ≤ (((B.xSeq i).filter (B.Red.Adj (B.cvx i))).card : ℝ) := by
  obtain ⟨hnt, hmb⟩ := B.not_term_not_manyBluish_of_red_dboost hi
  have hcentral : B.CentralVertex (B.xSeq i) (B.cvx i) := B.chooseCentralVx_central hnt hmb
  have hxX : B.cvx i ∈ B.xSeq i := hcentral.1
  have hNBXle : (((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card : ℝ) ≤ B.μ * (B.xSeq i).card :=
    hcentral.2
  refine ⟨hNBXle, ?_⟩
  have hunion := B.filter_red_union_filter_blue (X := B.xSeq i) (x := B.cvx i)
  have hdisj := B.disjoint_filter_red_filter_blue (X := B.xSeq i) (x := B.cvx i)
  have hcardunion : ((B.xSeq i).filter (B.Red.Adj (B.cvx i))).card +
      ((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card = (B.xSeq i).card - 1 := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxX),
      Finset.card_singleton] at h1
    omega
  have hXpos : 1 ≤ (B.xSeq i).card := Finset.card_pos.mpr ⟨B.cvx i, hxX⟩
  have hcardunionR : (((B.xSeq i).filter (B.Red.Adj (B.cvx i))).card : ℝ) +
      (((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card : ℝ) = ((B.xSeq i).card : ℝ) - 1 := by
    have h1 : (((B.xSeq i).filter (B.Red.Adj (B.cvx i))).card +
        ((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card : ℝ) =
        (((B.xSeq i).card - 1 : ℕ) : ℝ) := by exact_mod_cast hcardunion
    rw [h1, Nat.cast_sub hXpos, Nat.cast_one]
  linarith [hcardunionR, hNBXle]

end Book

end CGMS

end CardCvxNeighbours

/-!
### `beta`

Lean counterpart of Isabelle's `beta`/`beta_eq`/`beta_ge0`
(`Book.thy` lines 993–1000, 1187–1189): `beta i`, the fraction of `Xseq i` that is
blue-adjacent to the central vertex `cvx i` — needed for `Bounding_X.
thy`'s `bigbeta`/`dboost_star`. The same ratio is also used *locally* (via `set β := ...`)
in the proof of `pseq_le_succ_and_beta_ge_of_dboostStep`.
-/

section Beta

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`beta i`**: the fraction of `Xseq i` blue-adjacent to `cvx i`.
Lean counterpart of Isabelle's `beta` (`Book.thy` lines 993–994,
folded together with `beta_eq`, `Book.thy` lines 996–998, since the Lean
development already indexes `Xseq`/`cvx` directly rather than through
`stepper`'s raw tuple). -/
@[expose] noncomputable def beta (i : ℕ) : ℝ :=
  (((B.xSeq i).filter (B.Blue.Adj (B.cvx i))).card : ℝ) / (B.xSeq i).card

/-- **`beta i ≥ 0`.** Lean counterpart of Isabelle's `beta_ge0`
(`Book.thy` line 1000). -/
theorem beta_ge0 (i : ℕ) : 0 ≤ B.beta i := by
  unfold beta; positivity

/-- **`beta i ≤ μ`**, at any step where the central vertex is
well-defined (`¬TerminationCondition`, `¬manyBluish`). Lean
counterpart of Isabelle's unnamed `beta i ≤ μ` fact (`Book.thy` lines
1186–1189). -/
theorem beta_le_mu {i : ℕ} (hnt : ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i))
    (hmb : ¬ B.manyBluish (B.xSeq i)) :
    B.beta i ≤ B.μ := by
  have hspec : B.CentralVertex (B.xSeq i) (B.chooseCentralVx (B.xSeq i) (B.ySeq i)) ∧
      B.weight (B.xSeq i) (B.ySeq i) (B.chooseCentralVx (B.xSeq i) (B.ySeq i)) =
        B.maxCentralVx (B.xSeq i) (B.ySeq i) :=
    Classical.epsilon_spec (p := fun x => B.CentralVertex (B.xSeq i) x ∧
      B.weight (B.xSeq i) (B.ySeq i) x = B.maxCentralVx (B.xSeq i) (B.ySeq i))
      (B.ex_best_central_vx hnt hmb)
  have hcv : B.CentralVertex (B.xSeq i) (B.cvx i) := hspec.1
  unfold CentralVertex at hcv
  unfold beta
  have hXcardpos : 0 < (B.xSeq i).card := Finset.card_pos.mpr ⟨B.cvx i, hcv.1⟩
  rw [div_le_iff₀ (by exact_mod_cast hXcardpos)]
  exact hcv.2

end Book

end CGMS

end Beta

/-!
### `Big_Red_5_6_Ramsey`

Lean counterpart of Isabelle's `Big_Red_5_6_Ramsey` (`Red_Steps.thy` lines 109–132): the parameter
condition on `(c, l)` that `Red_5_6_Ramsey` (below) needs, established for all sufficiently large
`l`.
-/

section BigRed56Ramsey

namespace CGMS

open Filter

/-- **`Big_Red_5_6_Ramsey c l`**: the size/parameter conditions
`Red_5_6_Ramsey` needs. Lean counterpart of Isabelle's `Big_Red_5_6_
Ramsey` (`Red_Steps.thy` lines 109–112). -/
def BigRed56Ramsey (c : ℝ) (l : ℕ) : Prop :=
  3 ≤ ⌈(l : ℝ) ^ ((3 : ℝ) / 4)⌉₊ ∧
    (l : ℝ) ^ ((3 : ℝ) / 4) * (c - 1 / 32) ≤ -1 ∧
    ∀ k : ℕ, l ≤ k →
      (k : ℝ) * (c * (l : ℝ) ^ ((3 : ℝ) / 4) * Real.log k - (k : ℝ) ^ ((7 : ℝ) / 8) / 4) ≤ -1


/-- **`Big_Red_5_6_Ramsey`**: for `0 < c < 1/32`, `Big_Red_5_6_Ramsey c
l` holds for all sufficiently large `l`. Lean counterpart of Isabelle's
`Big_Red_5_6_Ramsey` (`Red_Steps.thy` lines 115–132). -/
private theorem bigRed56Ramsey {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 32) :
    ∀ᶠ l : ℕ in atTop, BigRed56Ramsey c l := by
  -- The key domination fact, established at a single index first.
  have hD0 : ∀ᶠ l : ℕ in atTop,
      (l : ℝ) * (c * (l : ℝ) ^ ((3 : ℝ) / 4) * Real.log l - (l : ℝ) ^ ((7 : ℝ) / 8) / 4) ≤ -1 := by
    have hcoef : (0 : ℝ) < 1 / 4 - 8 * c := by linarith
    have hNfilter : ∀ᶠ l : ℕ in atTop, (1 : ℝ) ≤ (l : ℝ) ^ ((15 : ℝ) / 8) * (1 / 4 - 8 * c) := by
      have htend : Tendsto (fun l : ℕ => (l : ℝ) ^ ((15 : ℝ) / 8) * (1 / 4 - 8 * c)) atTop atTop :=
        Filter.Tendsto.atTop_mul_const hcoef
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 15 / 8)).comp tendsto_natCast_atTop_atTop)
      exact htend.eventually_ge_atTop 1
    filter_upwards [Filter.eventually_gt_atTop 0, hNfilter] with l hlpos hlbig
    have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hlpos
    have hlog : Real.log (l : ℝ) ≤ 8 * (l : ℝ) ^ ((1 : ℝ) / 8) := log_le_eight_mul_rpow_eighth hlR
    have hA : (l : ℝ) ^ ((7 : ℝ) / 4) = (l : ℝ) * (l : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [show (7 : ℝ) / 4 = 1 + 3 / 4 by norm_num, Real.rpow_add hlR, Real.rpow_one]
    have hB : (l : ℝ) ^ ((15 : ℝ) / 8) = (l : ℝ) * (l : ℝ) ^ ((7 : ℝ) / 8) := by
      rw [show (15 : ℝ) / 8 = 1 + 7 / 8 by norm_num, Real.rpow_add hlR, Real.rpow_one]
    have hC : (l : ℝ) ^ ((7 : ℝ) / 4) * (l : ℝ) ^ ((1 : ℝ) / 8) = (l : ℝ) ^ ((15 : ℝ) / 8) := by
      rw [← Real.rpow_add hlR]; norm_num
    have hexp : (l : ℝ) * (c * (l : ℝ) ^ ((3 : ℝ) / 4) * Real.log l - (l : ℝ) ^ ((7 : ℝ) / 8) / 4) =
        c * (l : ℝ) ^ ((7 : ℝ) / 4) * Real.log l - (l : ℝ) ^ ((15 : ℝ) / 8) / 4 := by
      rw [hA, hB]; ring
    have hcnonneg : (0 : ℝ) ≤ c * (l : ℝ) ^ ((7 : ℝ) / 4) :=
      mul_nonneg hc0.le (Real.rpow_nonneg hlR.le _)
    have hstep : c * (l : ℝ) ^ ((7 : ℝ) / 4) * Real.log l ≤ 8 * c * (l : ℝ) ^ ((15 : ℝ) / 8) := by
      calc c * (l : ℝ) ^ ((7 : ℝ) / 4) * Real.log l
          ≤ c * (l : ℝ) ^ ((7 : ℝ) / 4) * (8 * (l : ℝ) ^ ((1 : ℝ) / 8)) :=
            mul_le_mul_of_nonneg_left hlog hcnonneg
        _ = 8 * c * ((l : ℝ) ^ ((7 : ℝ) / 4) * (l : ℝ) ^ ((1 : ℝ) / 8)) := by ring
        _ = 8 * c * (l : ℝ) ^ ((15 : ℝ) / 8) := by rw [hC]
    have hlbig2 : (l : ℝ) ^ ((15 : ℝ) / 8) / 4 - 8 * c * (l : ℝ) ^ ((15 : ℝ) / 8) ≥ 1 := by
      nlinarith [hlbig]
    rw [hexp]
    linarith [hstep, hlbig2]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hD0
  have hlim : Tendsto (fun l : ℕ => (l : ℝ) ^ ((3 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
  have hcond1 : ∀ᶠ l : ℕ in atTop, 3 ≤ ⌈(l : ℝ) ^ ((3 : ℝ) / 4)⌉₊ := by
    filter_upwards [hlim.eventually_ge_atTop 3] with l hl
    exact_mod_cast hl.trans (Nat.le_ceil _)
  have hcond2 : ∀ᶠ l : ℕ in atTop, (l : ℝ) ^ ((3 : ℝ) / 4) * (c - 1 / 32) ≤ -1 := by
    have htend := Filter.Tendsto.atTop_mul_const (by linarith : (0 : ℝ) < 1 / 32 - c) hlim
    filter_upwards [htend.eventually_ge_atTop 1] with l hl
    linarith
  filter_upwards [hcond1, hcond2, Filter.eventually_ge_atTop N] with l hl1 hl2 hlN
  refine ⟨hl1, hl2, fun k hlk => ?_⟩
  have hlkR : (l : ℝ) ≤ k := by exact_mod_cast hlk
  have hlogk : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hmono : c * (l : ℝ) ^ ((3 : ℝ) / 4) * Real.log k ≤
      c * (k : ℝ) ^ ((3 : ℝ) / 4) * Real.log k := by gcongr
  exact (mul_le_mul_of_nonneg_left (by linarith) k.cast_nonneg).trans (hN k (hlN.trans hlk))

end CGMS

end BigRed56Ramsey

/-!
### `Red_5_6_Ramsey`

Lean counterpart of Isabelle's `Red_5_6_Ramsey` (`Red_Steps.thy` lines
134–195): given `BigRed56Ramsey c l` and `l ≤ k`, a Ramsey lower
bound `exp(c·l^(3/4)·ln k) ≤ RN k ⌈l^(3/4)⌉`. Combines the
parameter facts `bigRed56Ramsey` with `lt_ramseyNumber_of_biased` at `p := k^(-1/8)`.
-/

section Red56Ramsey

namespace CGMS

open SimpleGraph

open CGMS

/-- **`Red_5_6_Ramsey`**: for `0<c<1/32`, `l≤k`, and `BigRed56Ramsey c
l`, `exp(c·l^(3/4)·ln k) ≤ RN k ⌈l^(3/4)⌉`. -/
private theorem red_5_6_ramsey {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 32) {l k : ℕ} (hlk : l ≤ k)
    (hbig : BigRed56Ramsey c l) :
    Real.exp (c * (l : ℝ) ^ ((3 : ℝ) / 4) * Real.log k) ≤
      (ramseyNumber ![k, ⌈(l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ) := by
  obtain ⟨hcond1, hcond2, hcond3⟩ := hbig
  set s : ℕ := ⌈(l : ℝ) ^ ((3 : ℝ) / 4)⌉₊ with hsdef
  set r : ℕ := ⌊Real.exp (c * (l : ℝ) ^ ((3 : ℝ) / 4) * Real.log k)⌋₊ with hrdef
  have hl0 : l ≠ 0 := by
    rintro rfl
    simp [hsdef] at hcond1
  have hlR1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl0
  have hsl : s ≤ l := by
    refine Nat.ceil_le.mpr ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hlR1 (by norm_num : (3 : ℝ) / 4 ≤ 1)
  have hk3 : 3 ≤ k := hcond1.trans (hsl.trans hlk)
  have hkR3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hkpos : (0 : ℝ) < k := by linarith
  have hlog : (2 : ℝ) / 3 ≤ Real.log k :=
    (by linarith [Real.log_two_gt_d9] : (2 : ℝ) / 3 ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (by linarith))
  set p : ℝ := (k : ℝ) ^ ((-1 : ℝ) / 8) with hpdef
  have hp0 : 0 < p := Real.rpow_pos_of_pos hkpos _
  have hp1 : p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hexp : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two
  -- `r ^ m ≤ exp (m · c · l^(3/4) · log k)`
  have hr : ∀ m : ℕ, (r : ℝ) ^ m ≤
      Real.exp (m * (c * (l : ℝ) ^ ((3 : ℝ) / 4) * Real.log k)) := fun m => by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_nonneg _)) m
  have hleft : (r : ℝ) ^ s * p ^ ((s : ℝ) ^ 2 / 4) < 1 / 2 := by
    have hB : p ^ ((s : ℝ) ^ 2 / 4) = Real.exp (-(s : ℝ) ^ 2 / 32 * Real.log k) := by
      rw [hpdef, Real.rpow_def_of_pos hkpos, ← Real.exp_mul]
      ring_nf
    have hC : c * (l : ℝ) ^ ((3 : ℝ) / 4) - s / 32 ≤ -1 := by
      linarith [(Nat.le_ceil ((l : ℝ) ^ ((3 : ℝ) / 4)) : (l : ℝ) ^ ((3 : ℝ) / 4) ≤ s)]
    have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hcond1
    have hexpo : (s : ℝ) * (c * (l : ℝ) ^ ((3 : ℝ) / 4) * Real.log k) +
        -(s : ℝ) ^ 2 / 32 * Real.log k ≤ -1 := by
      have : (s : ℝ) * (c * (l : ℝ) ^ ((3 : ℝ) / 4)) - s ^ 2 / 32 ≤ -3 := by nlinarith
      nlinarith
    calc (r : ℝ) ^ s * p ^ ((s : ℝ) ^ 2 / 4)
        ≤ Real.exp (s * (c * (l : ℝ) ^ ((3 : ℝ) / 4) * Real.log k)) *
          Real.exp (-(s : ℝ) ^ 2 / 32 * Real.log k) :=
          hB ▸ mul_le_mul_of_nonneg_right (hr s) (by positivity)
      _ ≤ Real.exp (-1) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexpo
      _ < 1 / 2 := hexp
  have hright : (r : ℝ) ^ k * Real.exp (-p * (k : ℝ) ^ 2 / 4) < 1 / 2 := by
    have hpk : p * k = (k : ℝ) ^ ((7 : ℝ) / 8) := by
      rw [hpdef, ← Real.rpow_add_one hkpos.ne']
      norm_num
    calc (r : ℝ) ^ k * Real.exp (-p * (k : ℝ) ^ 2 / 4)
        ≤ Real.exp (k * (c * (l : ℝ) ^ ((3 : ℝ) / 4) * Real.log k)) *
          Real.exp (-p * (k : ℝ) ^ 2 / 4) := mul_le_mul_of_nonneg_right (hr k) (by positivity)
      _ ≤ Real.exp (-1) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := hcond3 k hlk
        have h3 : p * (k : ℝ) ^ 2 = k * (k : ℝ) ^ ((7 : ℝ) / 8) := by rw [← hpk]; ring
        linarith
      _ < 1 / 2 := hexp
  have hlt : r < ramseyNumber ![s, k] :=
    lt_ramseyNumber_of_biased r s k p (by linarith) hp0 hp1 (by omega) (by omega)
  rw [ramseyNumber_comm k s]
  exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hlt)

end CGMS

end Red56Ramsey

/-!
### `Big_Red_5_6`/`Red_5_6`

Lean counterpart of Isabelle's `ineq_Red_5_6`/`Big_Red_5_6`/`Red_5_6`
(`Red_Steps.thy` lines 197–221): the `Book`-context wrapper turning
`red_5_6_ramsey`'s per-`(c,l,k)` bound into a bound
on `RN k ⌈l^(3/4)⌉` in terms of `RN k (m_of l)`, via `ramseyNumber_le_
pow_pred`. The statement of `Red_5_6` takes `Big_Red_5_6 l` as a
hypothesis, exactly as `Red_5_6_Ramsey` takes `BigRed56Ramsey c l`
as a hypothesis; the asymptotic *existence* of `Big_Red_5_6 l` for
large `l` (Isabelle's own `Big_Red_5_6` lemma, `real_asymp`-based) is proved in the next
section.
-/

section Red56

namespace CGMS

open SimpleGraph

open CGMS

/-- **`ineq_Red_5_6 c l`**: `red_5_6_ramsey`'s conclusion, packaged as a
`Prop` for a fixed `(c,l)` ranging over all `k ≥ l`. Lean counterpart of
Isabelle's `ineq_Red_5_6` (`Red_Steps.thy` line 197). -/
def ineqRed56 (c : ℝ) (l : ℕ) : Prop :=
  ∀ k : ℕ, l ≤ k →
    Real.exp (c * (l : ℝ) ^ ((3 : ℝ) / 4) * Real.log k) ≤
      (ramseyNumber ![k, ⌈(l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ)

/-- **`Big_Red_5_6 l`**: the size requirement `Red_5_6` needs. Lean
counterpart of Isabelle's `Big_Red_5_6` (`Red_Steps.thy` lines 199–200). -/
@[expose] def BigRed56 (l : ℕ) : Prop :=
  (6 : ℝ) + mOf l ≤ (1 / 128 : ℝ) * (l : ℝ) ^ ((3 : ℝ) / 4) ∧ ineqRed56 (1 / 128) l

/-- **`ineq_Red_5_6 c l` holds whenever `BigRed56Ramsey c l` does**, for
`0<c<1/32` — immediate from `red_5_6_ramsey`, universally
quantified over `k`. -/
private theorem ineqRed56_of_bigRed56Ramsey {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 32) {l : ℕ}
    (hbig : BigRed56Ramsey c l) : ineqRed56 c l := fun _k hlk =>
  red_5_6_ramsey hc0 hc1 hlk hbig

variable (B : Book)

/-- **`Red_5_6`**: given `BigRed56 B.l`, `RN B.k ⌈l^(3/4)⌉ ≥ B.k^6 · RN
B.k (m_of B.l)`. Lean counterpart of Isabelle's `Red_5_6` (`Red_Steps.
thy` lines 216–221, in the `Book` context). -/
theorem ramseyNumber_ceil_rpow_ge_pow_mul (hbig : BigRed56 B.l) :
    B.k ^ 6 * ramseyNumber ![B.k, (mOf B.l)] ≤
        ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] := by
  obtain ⟨hc1, hc2⟩ := hbig
  have hkpos : 0 < B.k := B.toNoCliques.k_pos
  have hlpos : 0 < B.l := B.toNoCliques.l_pos
  have hkR1 : (1 : ℝ) ≤ (B.k : ℝ) := by exact_mod_cast hkpos
  have hkR0 : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast hkpos
  have hlR0 : (0 : ℝ) < (B.l : ℝ) := by exact_mod_cast hlpos
  have hmpos : 0 < mOf B.l := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hlR0 _)
  -- `RN k (m_of l) ≤ k^(m_of l)`.
  have hstep1 : ramseyNumber ![B.k, (mOf B.l)] ≤ B.k ^ mOf B.l := by
    have h1 : ramseyNumber ![B.k, (mOf B.l)] ≤ B.k ^ (mOf B.l - 1) :=
      ramseyNumber_le_pow_pred hkpos hmpos
    exact h1.trans (Nat.pow_le_pow_right hkpos (Nat.sub_le _ _))
  -- `k^6 · RN k (m_of l) ≤ k^(6+m_of l)`.
  have hstep2 : B.k ^ 6 * ramseyNumber ![B.k, (mOf B.l)] ≤ B.k ^ (6 + mOf B.l) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hstep1
  -- `k^(6+m_of l) ≤ exp(c·l^(3/4)·ln k)`.
  have hstep3 : (B.k : ℝ) ^ (6 + mOf B.l) ≤
      Real.exp ((1 / 128 : ℝ) * (B.l : ℝ) ^ ((3 : ℝ) / 4) * Real.log B.k) := by
    rw [← Real.rpow_natCast (B.k : ℝ) (6 + mOf B.l), Real.rpow_def_of_pos hkR0]
    apply Real.exp_le_exp.mpr
    have hlogk0 : 0 ≤ Real.log (B.k : ℝ) := Real.log_nonneg hkR1
    have := mul_le_mul_of_nonneg_right hc1 hlogk0
    push_cast at this ⊢
    linarith [this]
  -- `exp(c·l^(3/4)·ln k) ≤ RN k ⌈l^(3/4)⌉`.
  have hstep4 : Real.exp ((1 / 128 : ℝ) * (B.l : ℝ) ^ ((3 : ℝ) / 4) * Real.log B.k) ≤
      (ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ) := hc2 B.k B.l_le_k
  have hfinal : ((B.k ^ 6 * ramseyNumber ![B.k, (mOf B.l)] : ℕ) : ℝ) ≤
      (ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ) := by
    calc ((B.k ^ 6 * ramseyNumber ![B.k, (mOf B.l)] : ℕ) : ℝ)
        ≤ ((B.k ^ (6 + mOf B.l) : ℕ) : ℝ) := by exact_mod_cast hstep2
      _ = (B.k : ℝ) ^ (6 + mOf B.l) := by push_cast; ring
      _ ≤ Real.exp ((1 / 128 : ℝ) * (B.l : ℝ) ^ ((3 : ℝ) / 4) * Real.log B.k) := hstep3
      _ ≤ (ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ) := hstep4
  exact_mod_cast hfinal

end CGMS

end Red56

/-!
### `Big_Red_5_6`

Lean counterpart of Isabelle's `Big_Red_5_6` (`Red_Steps.thy` lines
203–214): `BigRed56 l` holds for all sufficiently large `l`. Combines
`Big_Red_5_6_Ramsey` (via `ineqRed56_of_bigRed56Ramsey`) for the second conjunct with an
asymptotic domination fact
(`l^(2/3) = o(l^(3/4))`, via the same `Filter.Tendsto`/`tendsto_rpow_
atTop` route as `bigRed56Ramsey`) for the first.
-/

section BigRed56

namespace CGMS

open Filter

/-- **`BigRed56` holds for all sufficiently large `l`.** Lean
counterpart of Isabelle's `Big_Red_5_6` (`Red_Steps.thy` lines 203–214). -/
private theorem bigRed56 : ∀ᶠ l : ℕ in atTop, BigRed56 l := by
  have hsecond : ∀ᶠ l : ℕ in atTop, ineqRed56 (1 / 128) l := by
    have h := bigRed56Ramsey (show (0 : ℝ) < 1 / 128 by norm_num)
      (show (1 / 128 : ℝ) < 1 / 32 by norm_num)
    filter_upwards [h] with l hl
    exact ineqRed56_of_bigRed56Ramsey (by norm_num) (by norm_num) hl
  have hfirst : ∀ᶠ l : ℕ in atTop, (6 : ℝ) + (mOf l : ℝ) ≤ (1 / 128 : ℝ) *
      (l : ℝ) ^ ((3 : ℝ) / 4) := by
    have h12 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
      tendsto_natCast_atTop_atTop
    have h23 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [h12.eventually_ge_atTop 256, h23.eventually_ge_atTop 8,
      eventually_ge_atTop 1] with l h1 h2 hl
    have hlR : (0 : ℝ) < l := by exact_mod_cast hl
    have hcomb : (l : ℝ) ^ ((2 : ℝ) / 3) * (l : ℝ) ^ ((1 : ℝ) / 12) = (l : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hlR]; norm_num
    have hceil : (mOf l : ℝ) < (l : ℝ) ^ ((2 : ℝ) / 3) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hlR.le _)
    simp only [Function.comp] at h1 h2
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ (l : ℝ) ^ ((2 : ℝ) / 3))]
  filter_upwards [hfirst, hsecond] with l h1 h2
  exact ⟨h1, h2⟩

end CGMS

end BigRed56

/-!
### `Big_Red_5_4`

Lean counterpart of Isabelle's `Big_Red_5_4` (`Red_Steps.thy` lines
246–253): the size requirement `Red_5_4` needs, established for all
sufficiently large `l`. `Red_5_4` itself (the substantial `Book`-context
weight-bound proposition using it, `Red_Steps.thy` lines 258–371) is proved in
`CGMS.RedSteps.Lemma`; this file only builds the parameter-existence half.
-/

section BigRed54

namespace CGMS

open Filter

/-- **`Big_Red_5_4 l`**: the size requirement `Red_5_4` needs. Lean
counterpart of Isabelle's `Big_Red_5_4` (`Red_Steps.thy` line 246). -/
@[expose] def BigRed54 (l : ℕ) : Prop :=
  BigRed56 l ∧ ∀ k : ℕ, l ≤ k → (k : ℝ) + 2 * (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 7

/-- **`BigRed54` holds for all sufficiently large `l`.** Lean
counterpart of Isabelle's `Big_Red_5_4` (`Red_Steps.thy` lines 249–253). -/
private theorem bigRed54 : ∀ᶠ l : ℕ in atTop, BigRed54 l := by
  have hD0 : ∀ᶠ k : ℕ in atTop, (k : ℝ) + 2 * (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 7 := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : 3 * (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 7 := by
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (k : ℝ) by linarith) 6, hkR]
    have h2 : (k : ℝ) ≤ (k : ℝ) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [h1, h2]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hD0
  have h2 : ∀ᶠ l : ℕ in atTop, ∀ k : ℕ, l ≤ k → (k : ℝ) + 2 * (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 7 := by
    filter_upwards [eventually_ge_atTop N] with l hl k hk
    exact hN k (hl.trans hk)
  filter_upwards [bigRed56, h2] with l h1 h2'
  exact ⟨h1, h2'⟩

end CGMS

end BigRed54

/-!
### `Big_Red_5_1`

Lean counterpart of Isabelle's `Big_Red_5_1` (`Red_Steps.thy` lines
496–518): the size requirement `Red_5_1` needs, established for all
sufficiently large `l`, at a *fixed* `μ < 1` (Isabelle states this
uniformly for `μ` ranging over an interval `{μ0..μ1}`; here only
the fixed-`μ` form is stated, which is what `Red_5_1` itself — the actual
consumer, at `Book`'s own fixed `μ` — needs). `Red_5_1` itself
(`Red_Steps.thy` lines 543–835) is proved in `CGMS.RedSteps.Lemma`.
-/

section BigRed51

namespace CGMS

open Filter

/-- **`Big_Red_5_1 μ l`**: the size requirements `Red_5_1` needs. Lean
counterpart of Isabelle's `Big_Red_5_1` (`Red_Steps.thy` line 496). -/
@[expose] def BigRed51 (μ : ℝ) (l : ℕ) : Prop :=
  (1 - μ) * l > 1 ∧ (l : ℝ) ^ ((5 : ℝ) / 2) ≥ 3 / (1 - μ) ∧ (l : ℝ) ^ ((1 : ℝ) / 4) ≥ 4 ∧
    BigRed54 l ∧ BigRed56 l

/-- **`BigRed51 μ` holds for all sufficiently large `l`**, at any fixed
`μ < 1`. Lean counterpart of Isabelle's `Big_Red_5_1` (`Red_Steps.thy`
lines 499–518), specialised to a single `μ` rather than Isabelle's
`{μ0..μ1}`-uniform statement. -/
theorem bigRed51 {μ : ℝ} (hμ1 : μ < 1) : ∀ᶠ l : ℕ in atTop, BigRed51 μ l := by
  have h1 : ∀ᶠ l : ℕ in atTop, (1 - μ) * l > 1 := by
    have htend : Tendsto (fun l : ℕ => (1 - μ) * (l : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    exact htend.eventually_gt_atTop 1
  have h2 : ∀ᶠ l : ℕ in atTop, (l : ℝ) ^ ((5 : ℝ) / 2) ≥ 3 / (1 - μ) := by
    have htend : Tendsto (fun l : ℕ => (l : ℝ) ^ ((5 : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp tendsto_natCast_atTop_atTop
    exact htend.eventually_ge_atTop _
  have h3 : ∀ᶠ l : ℕ in atTop, (l : ℝ) ^ ((1 : ℝ) / 4) ≥ 4 := by
    have htend : Tendsto (fun l : ℕ => (l : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    exact htend.eventually_ge_atTop 4
  filter_upwards [h1, h2, h3, bigRed54, bigRed56] with l hl1 hl2 hl3 hl4 hl5
  exact ⟨hl1, hl2, hl3, hl4, hl5⟩

end CGMS

end BigRed51

/-!
### `Big_Red_5_3`

Lean counterpart of Isabelle's `Big_Red_5_3` (`Red_Steps.thy` lines
839–853): the size
requirement `Red_5_3` needs, established for all sufficiently large
`l`, at a *fixed* `μ` with `0 < μ < 1` (as with `BigRed51`, we
keep the fixed-`μ` form rather than Isabelle's `{μ0..μ1}`-uniform
statement).
-/

section BigRed53

namespace CGMS

open Filter

/-- **`Big_Red_5_3 μ l`**: the size requirements `Red_5_3` needs. Lean
counterpart of Isabelle's `Big_Red_5_3` (`Red_Steps.thy` lines
839–842), with the `k`-conjunct's reciprocal inequality restated as
`k/ε/(1-ε) + 1 ≤ k^2` (equivalent to Isabelle's `1/k^2 ≤ 1/(k/ε/(1-
ε)+1)` whenever the right-hand denominator is positive, which it always
is here) — a friendlier form with no nested reciprocal. -/
@[expose] def BigRed53 (μ : ℝ) (l : ℕ) : Prop :=
  BigRed51 μ l ∧ ∀ k : ℕ, l ≤ k →
    1 < k ∧ 1 / (k : ℝ) ^ 2 ≤ μ ∧ (k : ℝ) / eps k / (1 - eps k) + 1 ≤ (k : ℝ) ^ 2

private lemma eps_le_quarter {k : ℕ} (hk : 256 ≤ k) : eps k ≤ 1 / 4 := by
  have h := Real.rpow_le_rpow (by norm_num) (show (256 : ℝ) ≤ k by exact_mod_cast hk)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)] at h
  rw [eps, show -(1 : ℝ) / 4 = -(1 / 4) by ring, Real.rpow_neg (by positivity), ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h; exact h)

/-- **`BigRed53 μ` holds for all sufficiently large `l`**, at any fixed
`0 < μ < 1`. Lean counterpart of Isabelle's `Big_Red_5_3`
(`Red_Steps.thy` lines 846–853), specialised to a single `μ` rather
than Isabelle's `{μ0..μ1}`-uniform statement. -/
theorem bigRed53 {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) : ∀ᶠ l : ℕ in atTop, BigRed53 μ l := by
  have h51 := bigRed51 hμ1
  have htendsto : Tendsto (fun l : ℕ => ((l : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hev2 : ∀ᶠ l : ℕ in atTop, ((l : ℝ) ^ 2)⁻¹ < μ := htendsto.eventually_lt_const hμ0
  have hev256 : ∀ᶠ l : ℕ in atTop, 256 ≤ l := Filter.eventually_ge_atTop 256
  filter_upwards [h51, hev2, hev256] with l hl1 hl2 hl3
  refine ⟨hl1, fun k hk => ?_⟩
  have hk256 : 256 ≤ k := hl3.trans hk
  have hkR256 : (256 : ℝ) ≤ k := by exact_mod_cast hk256
  have hkpos : (0 : ℝ) < k := by linarith
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hkl2 : 1 / (k : ℝ) ^ 2 ≤ ((l : ℝ) ^ 2)⁻¹ := by
    rw [inv_eq_one_div]
    gcongr
  -- the third conjunct: `k / ε / (1 - ε) = k^(5/4) / (1 - ε) ≤ 4/3 · k^(5/4) ≤ k^2 - 1`
  have hk34 : (2 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) := by
    have h := Real.rpow_le_rpow (by norm_num) hkR256 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    linarith
  have hksq : (2 : ℝ) * (k : ℝ) ^ ((5 : ℝ) / 4) ≤ (k : ℝ) ^ 2 := by
    have heq : (k : ℝ) ^ ((3 : ℝ) / 4) * (k : ℝ) ^ ((5 : ℝ) / 4) = (k : ℝ) ^ 2 := by
      rw [← Real.rpow_add hkpos]
      norm_num
    nlinarith [Real.rpow_nonneg hkpos.le ((5 : ℝ) / 4)]
  have hepsle := eps_le_quarter hk256
  have hkeeq : (k : ℝ) / eps k = (k : ℝ) ^ ((5 : ℝ) / 4) := by
    rw [div_eq_iff (eps_pos (by omega : 0 < k)).ne', eps, ← Real.rpow_add hkpos]
    norm_num
  have hfinal : (k : ℝ) / eps k / (1 - eps k) ≤ (4 : ℝ) / 3 * (k : ℝ) ^ ((5 : ℝ) / 4) := by
    rw [hkeeq, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - eps k)]
    nlinarith [Real.rpow_nonneg hkpos.le ((5 : ℝ) / 4)]
  exact ⟨by omega, hkl2.trans hl2.le, by nlinarith⟩

end CGMS

end BigRed53
