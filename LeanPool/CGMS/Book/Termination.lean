/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.Book.Step
import LeanPool.CGMS.Ramsey.Bounds
import Mathlib.Tactic.Linter.Style
import LeanPool.CGMS.ForMathlib.SimpleGraph

/-!
# Termination of the book algorithm

This file proves that the book algorithm terminates. First we show that the sets `A` and `B` of a
valid state are cliques of the appropriate colours, and hence `|A| < k` and `|B| < l`, and that
`Bseq` is monotone. We then develop the basic theory of the step classification `stepperKind`:
steps alternate between degree regularisation (even indices) and red, big blue or density-boost
steps (odd indices), and the sequence is frozen once the termination condition holds.

The termination proof proper shows that every `nextState` step performed before termination
strictly shrinks `X` (`next_state_smaller`), so that after more than `|X0|` such steps the
algorithm must have halted (`step_bound`, `stepClass_halted_nonempty`). This allows the
definition of `haltedPoint`, the first index at which the algorithm has halted. Finally we define
the sequence `pseq` of red densities.

This file translates part of the Isabelle theory `Book.thy` (lines 447–1315) from L. C. Paulson's
AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.cardA_lt_k`, `CGMS.Book.cardBs_lt_l`: in a valid state, `|A| < k` and `|B| < l`.
* `CGMS.Book.bSeq_subset_succ`: the sequence `Bseq` is monotone.
* `CGMS.Book.stepperKind_eq_halted_iff`: the algorithm has halted exactly when the termination
  condition holds.
* `CGMS.Book.next_state_smaller`: a step before termination strictly shrinks `X`.
* `CGMS.Book.step_bound`: after a step at index `2 i + 1`, `|Xseq (2 i + 1)| + i ≤ |X0|`.
* `CGMS.Book.stepClass_halted_nonempty`: the book algorithm terminates.
* `CGMS.Book.haltedPoint`: the first index at which the algorithm has halted.
* `CGMS.Book.pseq`: the red density at each step.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/
public section

/-!
### The book algorithm: `A`/`B` are small cliques

Lean counterpart of Isabelle's `A_Red_clique`/`B_Blue_clique`/`A_less_
k`/`B_less_l` (`Book.thy` lines 447–460): a valid state's `A`
component is always a Red clique, `B`'s a Blue clique, and — since
`noRedClique`/`noBlueClique` forbid a `k`-clique/`l`-clique respectively
— `card A < k` and `card Bs < l`.
-/

section CliqueBounds

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`A` is a Red clique.** Lean counterpart of Isabelle's `A_Red_
clique` (`Book.thy` lines 447–449). -/
theorem aRedClique {X Y A Bs : Finset B.V} (h : B.ValidState X Y A Bs) :
    B.Red.IsClique (↑A : Set B.V) := by
  rw [SimpleGraph.isClique_iff]
  exact h.2.1

/-- **`Bs` is a Blue clique.** Lean counterpart of Isabelle's `B_Blue_
clique` (`Book.thy` lines 447–449). -/
theorem bBlueClique {X Y A Bs : Finset B.V} (h : B.ValidState X Y A Bs) :
    B.Blue.IsClique (↑Bs : Set B.V) := by
  rw [SimpleGraph.isClique_iff]
  exact h.2.2.2.mono_right Set.subset_union_left

/-- **`card A < k`.** Lean counterpart of Isabelle's `A_less_k`
(`Book.thy` lines 451–454). -/
theorem cardA_lt_k {X Y A Bs : Finset B.V} (h : B.ValidState X Y A Bs) :
    A.card < B.k := by
  by_contra hge
  push Not at hge
  have hAnclique : B.Red.IsNClique A.card A := ⟨B.aRedClique h, rfl⟩
  obtain ⟨K', -, hK'clique⟩ := exists_subclique_of_isNClique hAnclique hge
  exact B.noRedClique ⟨K', hK'clique⟩

/-- **`card Bs < l`.** Lean counterpart of Isabelle's `B_less_l`
(`Book.thy` lines 456–459). -/
theorem cardBs_lt_l {X Y A Bs : Finset B.V} (h : B.ValidState X Y A Bs) :
    Bs.card < B.l := by
  by_contra hge
  push Not at hge
  have hBsnclique : B.Blue.IsNClique Bs.card Bs := ⟨B.bBlueClique h, rfl⟩
  obtain ⟨K', -, hK'clique⟩ := exists_subclique_of_isNClique hBsnclique hge
  exact B.noBlueClique ⟨K', hK'clique⟩

end Book

end CGMS

end CliqueBounds

/-!
### The book algorithm: `Bseq` is monotone

Lean counterpart of a building block Isabelle's `bblue_step_limit`
needs (`Book.thy` lines 703–704, `bSeq_Suc_subset`): `Bseq n ⊆ Bseq (n+1)`
for every `n` — the book-building recursion's fourth component never
shrinks. Immediate by cases on `stepper`'s own three-way `if`/`let`
structure: frozen and `red_step` leave it untouched, `degreeReg` leaves
it untouched too (only the first component changes), and `big_blue`/
`density_boost` only add to it (`Bs∪S`/`insert x Bs`).
-/

section BseqMono

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Bseq` is monotone.** Lean counterpart of Isabelle's `Bseq_Suc_
subset` (`Book.thy` lines 703–704). -/
theorem bSeq_subset_succ (n : ℕ) : B.bSeq n ⊆ B.bSeq (n + 1) := by
  change (B.stepper n).2.2.2 ⊆ (B.stepper (n + 1)).2.2.2
  conv_rhs => unfold stepper
  dsimp only
  split_ifs with hterm heven
  · exact subset_rfl
  · unfold degreeReg
    exact subset_rfl
  · unfold nextState
    dsimp only
    split_ifs with hmb hred
    · exact Finset.subset_union_left
    · exact subset_rfl
    · exact Finset.subset_insert _ _

end Book

end CGMS

end BseqMono

/-!
### The termination proof, part 1: basic `Step_class`/`stepper_kind` facts

Lean counterpart of the opening lemmas of Isabelle's "Termination proof"
subsection (`Book.thy` lines 1037–1126): a toolkit characterizing exactly when `stepper_kind
i` is `halted`/`dreg_step`/one of `{red_step,bblue_step,dboost_step}`, plus
the basic consequences (`stepper` freezes forever once `termination_
condition` holds; steps alternate even-`dreg`/odd-`{red,bblue,dboost}`;
consecutive-index relations `step_before_dreg`/`dreg_before_step`) that
`stepClass_halted_nonempty` (the termination proof itself, below) needs.
-/

section StepClassBasics

namespace CGMS

namespace Book

variable (B : Book)

/-- **`StepClass` membership unfolds to `stepperKind` membership.** -/
theorem mem_stepClass_iff {K : Set StepKind} {i : ℕ} :
    i ∈ B.StepClass K ↔ B.stepperKind i ∈ K := Iff.rfl

/-- **`StepClass {K}` membership unfolds to a `stepperKind` equality.** -/
theorem mem_stepClass_singleton_iff (K : StepKind) (i : ℕ) :
    i ∈ B.StepClass {K} ↔ B.stepperKind i = K := by
  simp [StepClass]

/-- **`stepperKind i = .halted ↔ TerminationCondition (xSeq i) (ySeq i)`.**
Lean counterpart of the case-split Isabelle performs inline against
`stepper_kind_def`/`next_state_kind_def` throughout `Book.thy`'s
"Termination proof" subsection. -/
theorem stepperKind_eq_halted_iff (i : ℕ) :
    B.stepperKind i = .halted ↔ B.TerminationCondition (B.xSeq i) (B.ySeq i) := by
  change B.stepperKind i = .halted ↔
      B.TerminationCondition (B.stepper i).1 (B.stepper i).2.1
  unfold stepperKind
  dsimp only
  split_ifs with hterm heven
  · simp [hterm]
  · simp [hterm]
  · unfold nextStateKind
    dsimp only
    split_ifs <;> simp [hterm]

/-- **`stepperKind i = .dregStep ↔ ¬TerminationCondition ∧ Even i`.** -/
theorem stepperKind_eq_dregStep_iff (i : ℕ) :
    B.stepperKind i = .dregStep ↔
      ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) ∧ Even i := by
  change B.stepperKind i = .dregStep ↔
      ¬ B.TerminationCondition (B.stepper i).1 (B.stepper i).2.1 ∧ Even i
  unfold stepperKind
  dsimp only
  split_ifs with hterm heven
  · simp [hterm]
  · exact ⟨fun _ => ⟨hterm, heven⟩, fun _ => rfl⟩
  · unfold nextStateKind
    dsimp only
    split_ifs <;> simp [hterm, heven]

/-- **`stepperKind i ∈ {redStep,bblueStep,dboostStep} ↔ ¬TerminationCondition
∧ ¬Even i`.** -/
theorem stepperKind_mem_RBS_iff (i : ℕ) :
    B.stepperKind i ∈ ({StepKind.redStep, .bblueStep, .dboostStep} : Set StepKind) ↔
      ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) ∧ ¬ Even i := by
  change B.stepperKind i ∈ _ ↔
      ¬ B.TerminationCondition (B.stepper i).1 (B.stepper i).2.1 ∧ ¬ Even i
  unfold stepperKind
  dsimp only
  split_ifs with hterm heven
  · simp [hterm]
  · simp [hterm, heven]
  · unfold nextStateKind
    dsimp only
    split_ifs <;> simp [hterm, heven]

/-- **`stepper` freezes forever once `TerminationCondition` holds.** Lean
counterpart of (the freezing behaviour built into) Isabelle's `stepper`
definition itself, made explicit as a standalone fact. -/
theorem stepper_succ_of_terminated (i : ℕ) (h : B.TerminationCondition (B.xSeq i) (B.ySeq i)) :
    B.stepper (i + 1) = B.stepper i := by
  show B.stepper (i + 1) = B.stepper i
  conv_lhs => unfold stepper
  dsimp only
  have h' : B.TerminationCondition (B.stepper i).1 (B.stepper i).2.1 := h
  split_ifs with hterm'
  · rfl
  · exact absurd h' hterm'

/-- **A step `dreg_step` at `i` requires `i` even.** Lean counterpart of
Isabelle's `step_even` (`Book.thy` line 1088). -/
theorem step_even {i : ℕ} (h : i ∈ B.StepClass {StepKind.dregStep}) : Even i :=
  ((B.stepperKind_eq_dregStep_iff i).mp ((B.mem_stepClass_singleton_iff .dregStep i).mp h)).2

/-- **A step in `{red,bblue,dboost}` at `i` requires `i` odd.** Lean
counterpart of Isabelle's `step_odd` (`Book.thy` line 1085). -/
theorem step_odd {i : ℕ} (h : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep}) :
    ¬ Even i :=
  ((B.stepperKind_mem_RBS_iff i).mp (B.mem_stepClass_iff.mp h)).2

/-- **`i` odd and not halted `⟹` `i ∈ {red,bblue,dboost}`.** Lean
counterpart of Isabelle's `not_halted_odd_RBS` (`Book.thy` line 1091). -/
theorem not_halted_odd_RBS {i : ℕ} (hh : i ∉ B.StepClass {StepKind.halted}) (hodd : ¬ Even i) :
    i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := by
  have hterm : ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) := fun hc =>
    hh ((B.mem_stepClass_singleton_iff .halted i).mpr ((B.stepperKind_eq_halted_iff i).mpr hc))
  exact B.mem_stepClass_iff.mpr ((B.stepperKind_mem_RBS_iff i).mpr ⟨hterm, hodd⟩)

/-- **`i` even and not halted `⟹` `i ∈ {dreg_step}`.** Lean counterpart of
Isabelle's `not_halted_even_dreg` (`Book.thy` line 1094). -/
theorem not_halted_even_dreg {i : ℕ} (hh : i ∉ B.StepClass {StepKind.halted}) (heven : Even i) :
    i ∈ B.StepClass {StepKind.dregStep} := by
  have hterm : ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) := fun hc =>
    hh ((B.mem_stepClass_singleton_iff .halted i).mpr ((B.stepperKind_eq_halted_iff i).mpr hc))
  exact (B.mem_stepClass_singleton_iff .dregStep i).mpr
    ((B.stepperKind_eq_dregStep_iff i).mpr ⟨hterm, heven⟩)

/-- **`i+1 ∈ {dreg_step} ⟹ i ∈ {red,bblue,dboost}`.** Lean counterpart of
Isabelle's `step_before_dreg` (`Book.thy` lines 1097–1100). -/
theorem step_before_dreg {i : ℕ} (h : (i + 1) ∈ B.StepClass {StepKind.dregStep}) :
    i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := by
  obtain ⟨hterm1, heven1⟩ :=
    (B.stepperKind_eq_dregStep_iff (i + 1)).mp
        ((B.mem_stepClass_singleton_iff .dregStep (i+1)).mp h)
  have hodd : ¬ Even i := by rw [Nat.even_add_one] at heven1; exact heven1
  have hterm0 : ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) := by
    intro hc
    have heq := B.stepper_succ_of_terminated i hc
    have hX : B.xSeq (i + 1) = B.xSeq i := by unfold xSeq; rw [heq]
    have hY : B.ySeq (i + 1) = B.ySeq i := by unfold ySeq; rw [heq]
    exact hterm1 (hX ▸ hY ▸ hc)
  exact B.mem_stepClass_iff.mpr ((B.stepperKind_mem_RBS_iff i).mpr ⟨hterm0, hodd⟩)

/-- **`i+1 ∈ {red,bblue,dboost} ⟹ i ∈ {dreg_step}`.** Lean counterpart of
Isabelle's `dreg_before_step` (`Book.thy` lines 1102–1105). -/
theorem dreg_before_step {i : ℕ}
    (h : (i + 1) ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep}) :
    i ∈ B.StepClass {StepKind.dregStep} := by
  obtain ⟨hterm1, hodd1⟩ := (B.stepperKind_mem_RBS_iff (i + 1)).mp (B.mem_stepClass_iff.mp h)
  have heven : Even i := by
    rw [Nat.even_add_one] at hodd1
    exact not_not.mp hodd1
  have hterm0 : ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) := by
    intro hc
    have heq := B.stepper_succ_of_terminated i hc
    have hX : B.xSeq (i + 1) = B.xSeq i := by unfold xSeq; rw [heq]
    have hY : B.ySeq (i + 1) = B.ySeq i := by unfold ySeq; rw [heq]
    exact hterm1 (hX ▸ hY ▸ hc)
  exact (B.mem_stepClass_singleton_iff .dregStep i).mpr
      ((B.stepperKind_eq_dregStep_iff i).mpr ⟨hterm0, heven⟩)

/-- **Once halted, always halted.** Lean counterpart of Isabelle's
`halted_imp_next_halted`/`halted_imp_ge_halted` (`Book.thy` lines
1053–1057), collapsed into the `∀n` form directly. -/
theorem halted_imp_ge_halted (i n : ℕ) (h : B.stepperKind i = .halted) :
    B.stepperKind (i + n) = .halted := by
  induction n with
  | zero => simpa using h
  | succ m ih =>
    have hterm := (B.stepperKind_eq_halted_iff (i + m)).mp ih
    have heq := B.stepper_succ_of_terminated (i + m) hterm
    have hX : B.xSeq (i + m + 1) = B.xSeq (i + m) := by unfold xSeq; rw [heq]
    have hY : B.ySeq (i + m + 1) = B.ySeq (i + m) := by unfold ySeq; rw [heq]
    have : B.stepperKind (i + m + 1) = .halted :=
      (B.stepperKind_eq_halted_iff (i + m + 1)).mpr (hX ▸ hY ▸ hterm)
    exact this

/-- **`Step_class {halted}` is closed upward.** Lean counterpart of
Isabelle's `Step_class_halted_forever` (`Book.thy` lines 1059–1060). -/
theorem stepClass_halted_forever {i j : ℕ} (hi : i ∈ B.StepClass {StepKind.halted})
    (hij : i ≤ j) : j ∈ B.StepClass {StepKind.halted} := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hij
  exact (B.mem_stepClass_singleton_iff .halted (i + n)).mpr
    (B.halted_imp_ge_halted i n ((B.mem_stepClass_singleton_iff .halted i).mp hi))

/-- **The complement of `Step_class {halted}` is closed downward.** Lean
counterpart of Isabelle's `Step_class_not_halted` (`Book.thy` lines
1062–1063). -/
theorem stepClass_not_halted {i j : ℕ} (hi : i ∉ B.StepClass {StepKind.halted})
    (hji : j ≤ i) : j ∉ B.StepClass {StepKind.halted} := fun hj =>
  hi (B.stepClass_halted_forever hj hji)

end Book

end CGMS

end StepClassBasics

/-!
### The termination proof, part 2: `next_state_smaller`

Lean counterpart of Isabelle's `ex_nonempty_blue_book`/`choose_blue_book_
psubset`/`next_state_smaller` (`Book.thy` lines 1195–1256): every `next_state`
step, applied while not yet terminated, strictly shrinks `X` — the fact
`step_bound` (below) needs to bound how many red/bblue/dboost
steps can occur before `X` runs out of room, driving the termination
proof.
-/

section NextStateSmaller

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **A many-bluish `X` has a bluish vertex, giving a singleton-book.**
Lean counterpart of Isabelle's `ex_nonempty_blue_book` (`Book.thy` lines
1195–1209). -/
theorem ex_nonempty_blue_book {X : Finset B.V} (hmb : B.manyBluish X) :
    ∃ x ∈ X, B.goodBlueBook X ({x}, X.filter (B.Blue.Adj x)) := by
  classical
  have hmpos : 0 < mOf B.l := Nat.ceil_pos.mpr (by have := B.toNoCliques.l_pos; positivity)
  have hRNpos : 0 < ramseyNumber ![B.k, (mOf B.l)] := ramseyNumber_pos B.toNoCliques.k_pos hmpos
  obtain ⟨x, hx⟩ : (X.filter (B.bluish X)).Nonempty := Finset.card_pos.mp (by
    have h : ramseyNumber ![B.k, (mOf B.l)] ≤ (X.filter (B.bluish X)).card := hmb
    omega)
  obtain ⟨hxX, hxbluish⟩ := Finset.mem_filter.mp hx
  refine ⟨x, hxX, ⟨⟨?_, ?_⟩, Finset.singleton_subset_iff.mpr hxX, Finset.filter_subset _ _, ?_⟩⟩
  · rw [Finset.disjoint_coe, Finset.disjoint_singleton_left]
    exact fun hxT => B.Blue.irrefl (Finset.mem_filter.mp hxT).2
  · intro a ha b hb hab
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha
    rw [ha] at hab ⊢
    rw [← Finset.coe_union] at hb
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with hb' | hb'
    · exact absurd (Finset.mem_singleton.mp hb').symm hab
    · exact (Finset.mem_filter.mp hb').2
  · have hbl : B.μ * (X.card : ℝ) ≤ ((X.filter (B.Blue.Adj x)).card : ℝ) := hxbluish
    simp only [Finset.card_singleton, pow_one]
    linarith [B.mu_pos, (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card)]

/-- **`choose_blue_book X`'s `T` is a proper subset of `X` when `X` is
many-bluish.** Lean counterpart of Isabelle's `choose_blue_book_psubset`
(`Book.thy` lines 1211–1225). -/
theorem choose_blue_book_psubset {X : Finset B.V} (hmb : B.manyBluish X) :
    (B.chooseBlueBook X).2 ≠ X := by
  obtain ⟨x, -, hgood⟩ := B.ex_nonempty_blue_book hmb
  have h1 : 1 ≤ B.bestBlueBookCard X := by simpa using B.card_le_bestBlueBookCard hgood
  have hS : 0 < (B.chooseBlueBook X).1.card := by rw [(B.chooseBlueBook_spec X).2]; omega
  intro hTX
  have hsub : (B.chooseBlueBook X).1 ⊆ (B.chooseBlueBook X).2 := by
    rw [hTX]; exact (B.chooseBlueBook_subset X).1
  exact hS.ne' (Finset.card_eq_zero.2
    ((Finset.disjoint_self_iff_empty _).mp ((B.chooseBlueBook_subset X).2.2.mono_right hsub)))

/-- **`next_state` strictly shrinks `X` when not yet terminated.** Lean
counterpart of Isabelle's `next_state_smaller` (`Book.thy` lines
1227–1256) — the key fact the termination proof (`step_bound`, below) is built on. -/
theorem next_state_smaller {X Y A Bs : Finset B.V} (hnt : ¬ B.TerminationCondition X Y) :
    (B.nextState X Y A Bs).1 ⊂ X := by
  show (B.nextState X Y A Bs).1 ⊂ X
  unfold nextState
  dsimp only
  split_ifs with hmb hred
  · exact (B.chooseBlueBook_subset X).2.1.ssubset_of_ne (B.choose_blue_book_psubset hmb)
  · have hcvx : B.chooseCentralVx X Y ∈ X := B.chooseCentralVx_mem hnt hmb
    exact Finset.filter_ssubset.mpr ⟨B.chooseCentralVx X Y, hcvx, B.Red.irrefl⟩
  · have hcvx : B.chooseCentralVx X Y ∈ X := B.chooseCentralVx_mem hnt hmb
    exact Finset.filter_ssubset.mpr ⟨B.chooseCentralVx X Y, hcvx, B.Blue.irrefl⟩

end Book

end CGMS

end NextStateSmaller

/-!
### The termination proof, part 3: `step_bound`, `stepClass_halted_nonempty`

Lean counterpart of Isabelle's `xSeq_Suc_subset`/`step_bound`/`Step_
class_halted_nonempty` (`Book.thy` lines 1265–1302): the actual termination proof for the
book algorithm — every odd, not-yet-terminated step strictly shrinks
`X` (`next_state_smaller`), so after more than `card X0`
red/bblue/dboost steps the algorithm must have halted.
-/

section TerminationProof

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Xseq 0 = X0`**: the first component of the initial state. -/
@[simp] theorem xSeq_zero : B.xSeq 0 = B.X0 := rfl

open scoped Classical in
/-- **`Xseq` is subset-monotone-decreasing at every step.** Lean
counterpart of Isabelle's `xSeq_Suc_subset` (used throughout `Book.thy`'s
termination proof, e.g. lines 1272, 1284). -/
theorem xSeq_subset_succ (n : ℕ) : B.xSeq (n + 1) ⊆ B.xSeq n := by
  change (B.stepper (n + 1)).1 ⊆ (B.stepper n).1
  conv_lhs => unfold stepper
  dsimp only
  split_ifs with hterm heven
  · exact subset_rfl
  · unfold degreeReg xDegreeReg
    exact Finset.filter_subset _ _
  · unfold nextState
    dsimp only
    split_ifs with hmb hred
    · exact (B.chooseBlueBook_subset _).2.1
    · exact Finset.filter_subset _ _
    · exact Finset.filter_subset _ _

/-- **`Xseq` strictly shrinks across an odd, not-yet-terminated step.**
Lean counterpart of the `next_state_smaller`-based reasoning inside
Isabelle's `step_bound` (`Book.thy` lines 1278–1282). -/
theorem xSeq_ssubset_succ_of_not_terminated_odd {n : ℕ} (hodd : ¬ Even n)
    (hnt : ¬ B.TerminationCondition (B.xSeq n) (B.ySeq n)) :
    B.xSeq (n + 1) ⊂ B.xSeq n := by
  change (B.stepper (n + 1)).1 ⊂ (B.stepper n).1
  conv_lhs => unfold stepper
  dsimp only
  split_ifs with hterm'
  · exact absurd hterm' hnt
  · exact B.next_state_smaller hnt

/-- **`step_bound`**: after a red/bblue/dboost step at index `2i+1`,
`card(Xseq(2i+1)) + i ≤ card X0`. Lean counterpart of Isabelle's
`step_bound` (`Book.thy` lines 1265–1288). -/
theorem step_bound (i : ℕ)
    (h : (2 * i + 1) ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep}) :
    (B.xSeq (2 * i + 1)).card + i ≤ B.X0.card := by
  induction i with
  | zero =>
    have hsub : B.xSeq 1 ⊆ B.xSeq 0 := B.xSeq_subset_succ 0
    rw [B.xSeq_zero] at hsub
    simpa using Finset.card_le_card hsub
  | succ i ih =>
    rw [show 2 * (i + 1) + 1 = 2 * i + 2 + 1 by ring] at h ⊢
    have hRBS1 : (2 * i + 1) ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} :=
      B.step_before_dreg (B.dreg_before_step h)
    obtain ⟨hnt, hodd⟩ :=
      (B.stepperKind_mem_RBS_iff (2 * i + 1)).mp (B.mem_stepClass_iff.mp hRBS1)
    have hstrict : B.xSeq (2 * i + 2) ⊂ B.xSeq (2 * i + 1) :=
      B.xSeq_ssubset_succ_of_not_terminated_odd hodd hnt
    have h1 := Finset.card_le_card (B.xSeq_subset_succ (2 * i + 2))
    have h2 := Finset.card_lt_card hstrict
    have hih := ih hRBS1
    omega

/-- **`Step_class {halted}` is nonempty**: the book algorithm actually
terminates. Lean counterpart of Isabelle's `Step_class_halted_nonempty`
(`Book.thy` lines 1290–1301) — the termination proof itself. -/
theorem stepClass_halted_nonempty : (B.StepClass {StepKind.halted}).Nonempty := by
  have hodd : ¬ Even (2 * (B.X0.card + 1) + 1) := by simp
  have hnotRBS : (2 * (B.X0.card + 1) + 1) ∉
      B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := by
    intro h
    have hb := B.step_bound (B.X0.card + 1) h
    omega
  have hhalted : (2 * (B.X0.card + 1) + 1) ∈ B.StepClass {StepKind.halted} := by
    by_contra hnh
    exact hnotRBS (B.not_halted_odd_RBS hnh hodd)
  exact ⟨2 * (B.X0.card + 1) + 1, hhalted⟩

end Book

end CGMS

end TerminationProof

/-!
### `halted_point`

Lean counterpart of Isabelle's `halted_point`/`halted_point_halted`/
`halted_point_minimal`/`halted_point_minimal'` (`Book.thy` lines
1303–1315): the index at which the book algorithm halts — the least element
of `Step_class {halted}`, well-defined now that that set is known
nonempty (`stepClass_halted_nonempty`).
-/

section HaltedPoint

namespace CGMS

namespace Book

variable (B : Book)

/-- **`halted_point`**: the least index at which the book algorithm has
halted. Lean counterpart of Isabelle's `halted_point` (`Book.thy` line
1303). -/
@[expose] noncomputable def haltedPoint : ℕ := sInf (B.StepClass {StepKind.halted})

/-- **`halted_point ∈ Step_class {halted}`.** Lean counterpart of
Isabelle's `halted_point_halted` (`Book.thy` lines 1305–1307). -/
theorem haltedPoint_halted : B.haltedPoint ∈ B.StepClass {StepKind.halted} :=
  Nat.sInf_mem B.stepClass_halted_nonempty

/-- **`i ∉ Step_class {halted} ↔ i < halted_point`.** Lean counterpart of
Isabelle's `halted_point_minimal` (`Book.thy` lines 1309–1312). -/
theorem haltedPoint_minimal (i : ℕ) :
    i ∉ B.StepClass {StepKind.halted} ↔ i < B.haltedPoint := by
  constructor
  · intro hi
    by_contra hge
    push Not at hge
    exact hi (B.stepClass_halted_forever B.haltedPoint_halted hge)
  · intro hlt hi
    have hle : B.haltedPoint ≤ i := Nat.sInf_le hi
    omega

/-- **`stepper_kind i ≠ halted ↔ i < halted_point`.** Lean counterpart of
Isabelle's `halted_point_minimal'` (`Book.thy` lines 1314–1315). -/
theorem haltedPoint_minimal' (i : ℕ) :
    B.stepperKind i ≠ .halted ↔ i < B.haltedPoint := by
  rw [← B.haltedPoint_minimal i]
  exact (B.mem_stepClass_singleton_iff .halted i).not

end Book

end CGMS

end HaltedPoint

/-!
### `pseq`

Lean counterpart of Isabelle's `pseq` (`Book.thy` line 905) plus the small facts about it
that `Red_5_8` needs: `pseq i`, the red density of the
book-building state at step `i`, `pseq_zero` (`pseq 0 = p0`), and
`not_halted_pee_gt` (a not-yet-halted step's density exceeds `1/k`,
directly from `TerminationCondition`'s own definition).
-/

section Pseq

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Yseq 0 = Y0`**: the second component of the initial state. -/
@[simp] theorem ySeq_zero : B.ySeq 0 = B.Y0 := rfl

/-- **`pseq i`**: the red density of the book-building state at step
`i`. Lean counterpart of Isabelle's `pseq` (`Book.thy` line 905). -/
@[expose] noncomputable def pseq (i : ℕ) : ℝ := genDensity B.Red (B.xSeq i) (B.ySeq i)

/-- **`pseq 0 = p0`.** Lean counterpart of Isabelle's `pee_eq_p0`
(`Book.thy` line 977). -/
@[simp] theorem pseq_zero : B.pseq 0 = B.p0 := by
  unfold pseq p0
  rw [B.xSeq_zero, B.ySeq_zero]

/-- **A not-yet-halted step's density exceeds `1/k`.** Lean counterpart
of Isabelle's `not_halted_pee_gt` (`Book.thy` lines 1065–1072, the
`pseq` conjunct only). -/
theorem not_halted_pee_gt {i : ℕ} (h : i ∉ B.StepClass {StepKind.halted}) :
    1 / (B.k : ℝ) < B.pseq i := by
  have hnt : ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) := fun hc =>
    h ((B.mem_stepClass_singleton_iff .halted i).mpr ((B.stepperKind_eq_halted_iff i).mpr hc))
  unfold TerminationCondition at hnt
  push Not at hnt
  exact hnt.2

end Book

end CGMS

end Pseq
