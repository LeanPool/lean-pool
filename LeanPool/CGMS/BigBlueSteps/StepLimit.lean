/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.BigBlueSteps.GoodBook
public import LeanPool.CGMS.Book.Step
import LeanPool.CGMS.Book.Termination
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset

/-!
# The number of big blue steps is limited

This file proves that the book algorithm performs at most `l^(3/4)` big blue steps
(`bblue_step_limit`). Each big blue step adds to the set `B` a blue clique `S` of size at least
`b_of l = ⌈l^(1/4)⌉` (this is Lemma 4.1, `Book.exists_goodBlueBook_card_ge`), while `|B| < l`
throughout. So there
can be at most `l / b_of l ≤ l^(3/4)` such steps. We write `BBLUES r` for the set of indices
below `r` of big blue steps, and prove `b_of l · |bblueSteps n| ≤ |bSeq n|` by induction on `n`
(`cardB_ge`).

This file translates part of the Isabelle theory `Big_Blue_Steps.thy` (lines 693–780) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.bblueSteps`: the set of indices below `r` of big blue steps.
* `CGMS.Book.stepperKind_eq_bblueStep_iff`: characterization of the big blue steps.
* `CGMS.Book.cardB_ge`: `b_of l · |bblueSteps n| ≤ |bSeq n|`.
* `CGMS.Book.bblue_step_limit`: there are at most `l^(3/4)` big blue steps.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/
public section

/-!
### `bblue_step_limit`, part 1: `BBLUES`, characterizing `stepperKind n = .bblueStep`

Lean counterpart of the start of Isabelle's `bblue_step_limit`
(`Big_Blue_Steps.thy` lines 697–699): `BBLUES r`, the
`Finset` of step indices below `r` whose `stepperKind` is `.bblueStep`,
and a characterization of exactly when `stepperKind n = .bblueStep`
holds — the fact `cardB_ge`'s induction needs to unfold each step.
-/

section BBlues

namespace CGMS

namespace Book

variable (B : Book)

open Classical in
/-- **`BBLUES r`**: the step indices below `r` whose `stepperKind` is
`.bblueStep`. Lean counterpart of Isabelle's `BBLUES` (`Big_Blue_Steps.
thy` line 699). -/
noncomputable def bblueSteps (r : ℕ) : Finset ℕ :=
  (Finset.range r).filter (fun m => B.stepperKind m = .bblueStep)

/-- **`BBLUES 0 = ∅`**: there are no step indices below `0`. -/
@[simp] theorem bblueSteps_zero : B.bblueSteps 0 = ∅ := by
  unfold bblueSteps; simp

/-- **Characterizing `stepperKind n = .bblueStep`.** Exactly when `(Xseq
n, Yseq n)` hasn't hit `termination_condition`, `n` is odd, and `Xseq n`
is many-bluish. Lean counterpart of the case-split Isabelle's proof
performs inline against `next_state_def`/`step_kind_defs`
(`Big_Blue_Steps.thy` lines 705–709). -/
theorem stepperKind_eq_bblueStep_iff (n : ℕ) :
    B.stepperKind n = .bblueStep ↔
      ¬ B.TerminationCondition (B.xSeq n) (B.ySeq n) ∧ ¬ Even n ∧ B.manyBluish (B.xSeq n) := by
  change B.stepperKind n = .bblueStep ↔
      ¬ B.TerminationCondition (B.stepper n).1 (B.stepper n).2.1 ∧ ¬ Even n ∧
        B.manyBluish (B.stepper n).1
  unfold stepperKind
  dsimp only
  split_ifs with hterm heven
  · simp [hterm]
  · simp [heven]
  · unfold nextStateKind
    dsimp only
    split_ifs with hmb hred
    · simp [hterm, heven, hmb]
    · simp [hterm, heven, hmb]
    · simp [hterm, heven, hmb]

end Book

end CGMS

end BBlues

/-!
### `bblue_step_limit`, part 2: `cardB_ge`

Lean counterpart of the induction inside Isabelle's `bblue_step_limit`
(`Big_Blue_Steps.thy` lines 700–730): `b_of l · card(BBLUES
n) ≤ card(Bseq n)` for every `n`. The base case is trivial (`BBLUES 0 =
Bseq 0 = ∅`); the successor case splits on whether step `m` is a
`bblue_step`. If not, `BBLUES`/`Bseq` are (weakly) unchanged, so the IH
transfers via `bSeq_subset_succ`. If so, `Bseq (m+1) = Bseq m ∪ S` and
`BBLUES (m+1) = insert m (BBLUES m)` where `S := (chooseBlueBook (Xseq
m)).1`; `Blue_4_1` (`Book.exists_goodBlueBook_card_ge`) gives `l^(1/4) ≤ card S`, hence
(via `bestBlueBookCard`) `b_of l ≤ card S`, and `S`/`Bseq m` are
disjoint (`S ⊆ Xseq m`, `validState_stepper`'s `DisjointState`), so
`card(Bseq(m+1)) = card(Bseq m) + card S ≥ card(Bseq m) + b_of l ≥
b_of l·card(BBLUES m) + b_of l = b_of l·card(BBLUES(m+1))`.
-/

section CardBGe

namespace CGMS

namespace Book

variable (B : Book)

/-- **`cardB_ge`**: `b_of l · card(bblueSteps n) ≤ card(bSeq n)` for every
`n`. Lean counterpart of Isabelle's `cardB_ge` (`Big_Blue_Steps.thy`
lines 700–730). -/
theorem cardB_ge (hbig : BigBlue41 B.μ B.l) (n : ℕ) :
    bOf B.l * (B.bblueSteps n).card ≤ (B.bSeq n).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hbb : B.stepperKind m = .bblueStep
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
      have hBBLUESsucc : B.bblueSteps (m + 1) = insert m (B.bblueSteps m) := by
        unfold bblueSteps
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hbb]
      have hmnotmem : m ∉ B.bblueSteps m := by
        unfold bblueSteps
        simp
      obtain ⟨S', T', hgood, hcard⟩ := B.exists_goodBlueBook_card_ge hmanyb hbig
      have hble : bOf B.l ≤ S.card := by
        rw [(B.chooseBlueBook_spec (B.xSeq m)).2]
        exact Nat.ceil_le.mpr (hcard.trans (by exact_mod_cast B.card_le_bestBlueBookCard hgood))
      have hdisj : Disjoint (B.bSeq m) S :=
        (B.validState_stepper m).1.2.2.1.symm.mono_right
          (B.chooseBlueBook_spec (B.xSeq m)).1.2.1
      rw [hBseqSucc, hBBLUESsucc, Finset.card_insert_of_notMem hmnotmem,
        Finset.card_union_of_disjoint hdisj, mul_add_one]
      omega
    · have hBBLUESeq : B.bblueSteps (m + 1) = B.bblueSteps m := by
        unfold bblueSteps
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hbb]
      rw [hBBLUESeq]
      exact ih.trans (Finset.card_le_card (B.bSeq_subset_succ m))

end Book

end CGMS

end CardBGe

/-!
### `bblue_step_limit`

Lean counterpart of Isabelle's `bblue_step_limit` itself (`Big_Blue_
Steps.thy` lines 693–780): `card(Step_class {bblue_step}) ≤ l^(3/4)`.
-/

section BblueStepLimit

namespace CGMS

namespace Book

variable (B : Book)

/-- **`bblue_step_limit`**: `card(Step_class {bblue_step}) ≤ l^(3/4)`.
Lean counterpart of Isabelle's `bblue_step_limit` (`Big_Blue_Steps.thy`
lines 693–780). -/
theorem bblue_step_limit (hbig : BigBlue41 B.μ B.l) :
    (B.StepClass {StepKind.bblueStep}).ncard ≤ (B.l : ℝ) ^ ((3 : ℝ) / 4) := by
  by_contra hcon
  push Not at hcon
  set s := B.StepClass {StepKind.bblueStep} with hsdef
  have hl0 : (0 : ℝ) ≤ (B.l : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfin : s.Finite := Set.finite_of_ncard_pos <| Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero] at hcon
    linarith
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hs_eq : s = ↑(B.bblueSteps (N + 1)) := by
    ext m
    simp only [bblueSteps, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun hm => ⟨Nat.lt_succ_of_le (hN hm), hm⟩, fun hm => hm.2⟩
  rw [hs_eq, Set.ncard_coe_finset] at hcon
  have hchainR : (bOf B.l : ℝ) * ((B.bblueSteps (N + 1)).card : ℝ) ≤ ((B.bSeq (N + 1)).card : ℝ) :=
      by
    exact_mod_cast B.cardB_ge hbig (N + 1)
  have hltR : ((B.bSeq (N + 1)).card : ℝ) < (B.l : ℝ) := by
    exact_mod_cast B.cardBs_lt_l (B.validState_stepper (N + 1))
  have hlR : (B.l : ℝ) = (B.l : ℝ) ^ ((1 : ℝ) / 4) * (B.l : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]
    norm_num
  have hmul : (B.l : ℝ) ^ ((1 : ℝ) / 4) * (B.l : ℝ) ^ ((3 : ℝ) / 4) ≤
      (bOf B.l : ℝ) * ((B.bblueSteps (N + 1)).card : ℝ) :=
    mul_le_mul (Nat.le_ceil _) hcon.le hl0 (Nat.cast_nonneg _)
  linarith

end Book

end CGMS

end BblueStepLimit
