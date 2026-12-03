/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.BigBlueSteps.BlueBook
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset

/-!
# The book algorithm: steps and the state sequence

This file defines the step function of the book algorithm and the sequence of states it
generates. Given a state `(X, Y, A, B)`, the function `nextState` performs a big blue step if `X`
has many bluish vertices, and otherwise a red step or a density-boost step at the central vertex
`chooseCentralVx X Y`. The sequence `stepper` alternates degree regularisation and `nextState`,
and freezes once the termination condition holds; its components are the sequences `Xseq`, `Yseq`,
`Aseq` and `Bseq`. The classification `stepperKind` records which kind of step was performed at
each index, and `StepClass` is the set of indices of a given kind.

We then prove that every state of the sequence is valid (`validState_stepper`), by showing that
each kind of step preserves `ValidState`. This relies on the fact that, as long as the algorithm
has not terminated and `X` is not many-bluish, some central vertex exists, and
`chooseCentralVx X Y` lies in `X`.

This file translates part of the Isabelle theory `Book.thy` (lines 609–1022) from L. C. Paulson's
AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.nextState`: the step function of the book algorithm.
* `CGMS.Book.stepper`: the sequence of states of the algorithm.
* `CGMS.Book.xSeq`, `CGMS.Book.ySeq`, `CGMS.Book.aSeq`, `CGMS.Book.bSeq`: its four components.
* `CGMS.Book.StepKind`, `CGMS.Book.stepperKind`, `CGMS.Book.StepClass`: the kinds of step, and
  the set of indices of steps of given kinds.
* `CGMS.Book.chooseCentralVx_mem`: the chosen central vertex lies in `X`.
* `CGMS.Book.nextState_validState`: `nextState` preserves `ValidState`.
* `CGMS.Book.validState_stepper`: every state of the sequence is valid.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/
public section

/-!
### The book algorithm: `next_state`

Lean counterpart of the next part of Isabelle's book-algorithm machinery
(`Book.thy` lines 805–811): `next_state`, the deterministic function combining a
big-blue step, a red step, or a density-boost step into a single
state-to-state transition.
-/

section NextState

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

open Classical in
/-- **`next_state (X,Y,A,B)`**: the book-building step function — a
big-blue step if `X` is many-bluish, otherwise a red step or a
density-boost step at `choose_central_vx X Y` depending on `reddish`.
Lean counterpart of Isabelle's `next_state` (`Book.thy` lines 805–811);
see the section docstring for why Lean skips Isabelle's separate
`big_blue`/`red_step`/`density_boost` inductive relations and goes
straight to the assembled function. -/
@[expose] noncomputable def nextState (X Y A Bs : Finset B.V) :
    Finset B.V × Finset B.V × Finset B.V × Finset B.V :=
  if B.manyBluish X then
    let ST := B.chooseBlueBook X
    (ST.2, Y, A, Bs ∪ ST.1)
  else
    let x := B.chooseCentralVx X Y
    if B.Reddish X Y (genDensity B.Red X Y) x then
      (X.filter (B.Red.Adj x), Y.filter (B.Red.Adj x), insert x A, Bs)
    else
      (X.filter (B.Blue.Adj x), Y.filter (B.Red.Adj x), A, insert x Bs)

end Book

end CGMS

end NextState

/-!
### The book algorithm: `stepper`, `Xseq`/`Yseq`/`Aseq`/`Bseq`, `stepper_kind`, `Step_class`

Lean counterpart of the next part of Isabelle's book-algorithm
machinery (`Book.thy` lines 845–1022): `stepper` (the primitive-recursive state
sequence — degree regularisation on even steps, `next_state` on odd
steps, both frozen once `termination_condition` holds), its four
component projections, the `stepkind` classification of what each step
did, and `Step_class` (the set of step indices of a given kind).
-/

section Stepper

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

open Classical in
/-- **`stepper n`**: the book-building state after `n` steps —
`(X0,Y0,∅,∅)` at `n=0`, and at `n+1` either frozen (if `termination_
condition` already held at `n`), degree-regularised (`n` even), or
advanced via `next_state` (`n` odd). Lean counterpart of Isabelle's
`stepper` (`Book.thy` lines 845–849). -/
@[expose] noncomputable def stepper (n : ℕ) :
    Finset B.V × Finset B.V × Finset B.V × Finset B.V :=
  match n with
  | 0 => (B.X0, B.Y0, ∅, ∅)
  | m + 1 =>
    let (X, Y, A, Bs) := stepper m
    if B.TerminationCondition X Y then (X, Y, A, Bs)
    else if Even m then B.degreeReg X Y A Bs else B.nextState X Y A Bs

/-- **`Xseq i`**: the first component of `stepper i`. Lean counterpart
of Isabelle's `Xseq` (`Book.thy` line 901). -/
@[expose] noncomputable def xSeq (i : ℕ) : Finset B.V := (B.stepper i).1

/-- **`Yseq i`**: the second component of `stepper i`. Lean counterpart
of Isabelle's `Yseq` (`Book.thy` line 902). -/
@[expose] noncomputable def ySeq (i : ℕ) : Finset B.V := (B.stepper i).2.1

/-- **`Aseq i`**: the third component of `stepper i`. Lean counterpart
of Isabelle's `Aseq` (`Book.thy` line 903). -/
@[expose] noncomputable def aSeq (i : ℕ) : Finset B.V := (B.stepper i).2.2.1

/-- **`Bseq i`**: the fourth component of `stepper i`. Lean counterpart
of Isabelle's `Bseq` (`Book.thy` line 904). -/
@[expose] noncomputable def bSeq (i : ℕ) : Finset B.V := (B.stepper i).2.2.2

/-- **The five kinds of book-building step.** Lean counterpart of
Isabelle's `stepkind` datatype (`Book.thy` line 1004). -/
inductive StepKind
  | redStep
  | bblueStep
  | dboostStep
  | dregStep
  | halted
  deriving DecidableEq

open Classical in
/-- **`next_state_kind (X,Y,A,B)`**: which of the three `next_state`
cases applies. Lean counterpart of Isabelle's `next_state_kind`
(`Book.thy` lines 1009–1013). -/
@[expose] noncomputable def nextStateKind (X Y : Finset B.V) (_A _Bs : Finset B.V) : StepKind :=
  if B.manyBluish X then .bblueStep
  else
    let x := B.chooseCentralVx X Y
    if B.Reddish X Y (genDensity B.Red X Y) x then .redStep else .dboostStep

open Classical in
/-- **`stepper_kind i`**: what kind of step `stepper` took at index `i`
(`halted` once `termination_condition` holds, `dreg_step` on even
indices, otherwise whichever `next_state_kind` applies). Lean
counterpart of Isabelle's `stepper_kind` (`Book.thy` lines 1016–1019). -/
@[expose] noncomputable def stepperKind (i : ℕ) : StepKind :=
  let (X, Y, A, Bs) := B.stepper i
  if B.TerminationCondition X Y then .halted
  else if Even i then .dregStep else B.nextStateKind X Y A Bs

/-- **`Step_class knd`**: the set of step indices whose `stepper_kind`
lies in `knd`. Lean counterpart of Isabelle's `Step_class` (`Book.thy`
line 1022). -/
@[expose] def StepClass (knd : Set StepKind) : Set ℕ := {n | B.stepperKind n ∈ knd}

end Book

end CGMS

end Stepper

/-!
### The book algorithm: `valid_state0`, degree-regularisation preserves `ValidState`

Lean counterpart of the start of Isabelle's invariant-preservation chain
for the book algorithm (`Book.thy` lines 733–762 and 962): the base case
`valid_state0` (the initial state is valid) and `degreeReg_validState`
(degree regularisation preserves validity) — the first two links needed
before `valid_state_stepper`'s induction.
-/

section ValidStatePreservation

namespace CGMS

namespace Book

variable (B : Book)

/-- **The initial state is valid.** Lean counterpart of Isabelle's
`valid_state0` (`Book.thy` line 962). -/
theorem validState0 : B.ValidState B.X0 B.Y0 (∅ : Finset B.V) ∅ := by
  refine ⟨⟨B.disjoint_X0Y0, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
    Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
    Finset.disjoint_empty_right _⟩, ?_, ?_, ?_⟩ <;>
    · intro x hx
      simp at hx

open scoped Classical in
/-- **Degree regularisation preserves `ValidState`.** Lean counterpart
of Isabelle's `degree_reg_valid_state`, assembled from `degree_reg_
subset` (`Book.thy` line 916) and the state-invariant structure —
shrinking `X` to `X_degree_reg X Y ⊆ X` can only weaken `DisjointState`
and `RBState`'s `AllEdgesBetween` conjuncts, never break them. -/
theorem degreeReg_validState {X Y A Bs : Finset B.V} (h : B.ValidState X Y A Bs) :
    B.ValidState (B.xDegreeReg X Y) Y A Bs := by
  obtain ⟨⟨hXY, hXA, hXB, hYA, hYB, hAB⟩, hAA, hAXY, hBBX⟩ := h
  have hsub : B.xDegreeReg X Y ⊆ X := by unfold xDegreeReg; exact Finset.filter_subset _ _
  have hsubSet : (↑(B.xDegreeReg X Y) : Set B.V) ⊆ (↑X : Set B.V) :=
    Finset.coe_subset.2 hsub
  refine ⟨⟨hXY.mono_left hsub, hXA.mono_left hsub, hXB.mono_left hsub, hYA, hYB, hAB⟩,
    hAA, ?_, ?_⟩
  · exact hAXY.mono_right (Set.union_subset_union_left _ hsubSet)
  · exact hBBX.mono_right (Set.union_subset_union_right _ hsubSet)

end Book

end CGMS

end ValidStatePreservation

/-!
### The book algorithm: `ex_central_vertex`, `choose_central_vx X ∈ X`

Lean counterpart of the next part of Isabelle's book-algorithm
invariant-preservation chain (`Book.thy` lines 631–651 and 671–673): once `X` isn't
many-bluish and hasn't hit `termination_condition`, some vertex of `X`
is central, and `choose_central_vx X Y` (which picks a maximizing
central vertex when one exists) lies in `X`. This is the shared
prerequisite `red_step`/`density_boost`'s own invariant-preservation
proofs both need (their central vertex `x` must be shown to lie in `X`
before anything else about the step can be established), matching how
Isabelle proves it once (`ex_central_vertex`/`choose_central_vx_X`) and
reuses it in both.
-/

section CentralVertexExists

namespace CGMS

open SimpleGraph

/-- **`m_of l ≤ ⌈l^(3/4)⌉`.** A cheap consequence of `2/3 ≤ 3/4` and
`rpow`/`Nat.ceil` monotonicity — the bridge `ex_central_vertex` needs
between `many_bluish`'s `RN k (m_of l)` threshold and `termination_
condition`'s `RN k ⌈l^(3/4)⌉` one. Stated independently of `Book` (it
only depends on `l`), matching `mOf`/`bOf`'s own top-level style. -/
theorem mOf_le_ceil_rpow34 (l : ℕ) : mOf l ≤ ⌈(l : ℝ) ^ ((3 : ℝ) / 4)⌉₊ := by
  apply Nat.ceil_le_ceil
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · simp [hl0]
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hlpos) (by norm_num)

namespace Book

variable (B : Book)

open scoped Classical in
/-- **Some vertex not `bluish` exists in `X`, given `card{x∈X. bluish X
x} < card X`.** A purely combinatorial building block. -/
theorem exists_not_bluish {X : Finset B.V} (hlt : (X.filter (B.bluish X)).card < X.card) :
    ∃ x ∈ X, ¬ B.bluish X x := by
  by_contra h
  push Not at h
  exact absurd (Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨hx, h x hx⟩) (not_le.2 hlt)

open scoped Classical in
/-- **`ex_central_vertex`**: once `X` isn't many-bluish and `(X,Y)`
hasn't hit `termination_condition`, some vertex of `X` is central. Lean
counterpart of Isabelle's `ex_central_vertex` (`Book.thy` lines
631–646). -/
theorem ex_central_vertex {X Y : Finset B.V} (hterm : ¬ B.TerminationCondition X Y)
    (hmanyb : ¬ B.manyBluish X) : ∃ x, B.CentralVertex X x := by
  have hXcard : ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] < X.card := by
    have := (not_or.mp hterm).1
    omega
  have hbluecard : (X.filter (B.bluish X)).card < ramseyNumber ![B.k, (mOf B.l)] := by
    have h := (B.manyBluish_iff X).not.mp hmanyb
    omega
  have hmono : ramseyNumber ![B.k, (mOf B.l)] ≤ ramseyNumber ![B.k, ⌈(B.l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] :=
    ramseyNumber_mono_right (mOf_le_ceil_rpow34 B.l)
  have hlt : (X.filter (B.bluish X)).card < X.card := by omega
  obtain ⟨x, hxX, hnb⟩ := B.exists_not_bluish hlt
  exact ⟨x, hxX, by unfold bluish at hnb; linarith [not_le.mp hnb]⟩

/-- **`ex_best_central_vx`**: some vertex is central *and* achieves
`max_central_vx X Y`. Lean counterpart of Isabelle's `ex_best_central_vx`
(`Book.thy` lines 655–658), via Mathlib's `Finset.exists_max_image`
rather than Isabelle's `obtains_MAX`. -/
theorem ex_best_central_vx {X Y : Finset B.V} (hterm : ¬ B.TerminationCondition X Y)
    (hmanyb : ¬ B.manyBluish X) :
    ∃ x, B.CentralVertex X x ∧ B.weight X Y x = B.maxCentralVx X Y := by
  obtain ⟨x0, hx0⟩ := B.ex_central_vertex hterm hmanyb
  have hne : (B.centralVertexSet X).Nonempty := ⟨x0, B.mem_centralVertexSet.2 hx0⟩
  obtain ⟨x, hxmem, hxmax⟩ := Finset.exists_max_image (B.centralVertexSet X) (B.weight X Y) hne
  refine ⟨x, B.mem_centralVertexSet.1 hxmem, ?_⟩
  unfold maxCentralVx
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty (hne.image (B.weight X Y))
  have hmle : m ≤ B.weight X Y x := by
    obtain ⟨x', hx'mem, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
    exact hxmax x' hx'mem
  rw [hm]
  exact (le_antisymm hmle (Finset.le_max_of_eq (Finset.mem_image_of_mem _ hxmem) hm)).symm

/-- **`choose_central_vx X Y ∈ X`.** Lean counterpart of Isabelle's
`choose_central_vx_X` (`Book.thy` lines 671–673). -/
theorem chooseCentralVx_mem {X Y : Finset B.V} (hterm : ¬ B.TerminationCondition X Y)
    (hmanyb : ¬ B.manyBluish X) : B.chooseCentralVx X Y ∈ X := by
  exact (Classical.epsilon_spec (p := fun x => B.CentralVertex X x ∧
    B.weight X Y x = B.maxCentralVx X Y) (B.ex_best_central_vx hterm hmanyb)).1.1

end Book

end CGMS

end CentralVertexExists

/-!
### The book algorithm: `nextState` preserves `ValidState`, the `big_blue` case

Lean counterpart of the `big_blue` case of Isabelle's `next_state_valid`
(built there from `big_blue_disjoint_state`/`big_blue_RB_state`,
`Book.thy` lines 613–623): when `X`
is many-bluish, `nextState X Y A Bs = (T, Y, A, Bs∪S)` where `(S,T) :=
chooseBlueBook X`, and this preserves `ValidState`.
-/

section NextStateValidStateBblue

namespace CGMS

namespace Book

variable (B : Book)

/-- **The `big_blue` case of `next_state` preserves `ValidState`.** Lean
counterpart of Isabelle's `big_blue_disjoint_state`/`big_blue_RB_state`
(`Book.thy` lines 613–623), combined. -/
theorem nextState_validState_bblue {X Y A Bs : Finset B.V} (h : B.ValidState X Y A Bs) :
    B.ValidState (B.chooseBlueBook X).2 Y A (Bs ∪ (B.chooseBlueBook X).1) := by
  obtain ⟨⟨hXY, hXA, hXBs, hYA, hYBs, hABs⟩, hAA, hAXY, hBsBsX⟩ := h
  set S := (B.chooseBlueBook X).1 with hSdef
  set T := (B.chooseBlueBook X).2 with hTdef
  obtain ⟨⟨hSTset, hSST⟩, hSX, hTX, -⟩ := (B.chooseBlueBook_spec X).1
  have hST : Disjoint S T := Finset.disjoint_coe.mp hSTset
  have hTS : Disjoint T S := hST.symm
  refine ⟨⟨hXY.mono_left hTX, hXA.mono_left hTX,
    Finset.disjoint_union_right.mpr ⟨hXBs.mono_left hTX, hTS⟩,
    hYA, Finset.disjoint_union_right.mpr ⟨hYBs, hXY.symm.mono_right hSX⟩,
    Finset.disjoint_union_right.mpr ⟨hABs, hXA.symm.mono_right hSX⟩⟩,
    hAA, hAXY.mono_right
        (Set.union_subset_union_left _ (Finset.coe_subset.2 hTX)),
    ?_⟩
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_union] at hx
  rcases hx with hxBs | hxS
  · refine hBsBsX x hxBs y ?_ hxy
    rcases hy with hy | hy
    · rw [Finset.mem_coe, Finset.mem_union] at hy
      rcases hy with hy | hy
      · exact Set.mem_union_left _ (by exact_mod_cast hy)
      · exact Set.mem_union_right _ (by exact_mod_cast hSX hy)
    · exact Set.mem_union_right _ (by exact_mod_cast hTX (by exact_mod_cast hy))
  · rcases hy with hy | hy
    · rw [Finset.mem_coe, Finset.mem_union] at hy
      rcases hy with hyBs | hyS
      · exact (hBsBsX y hyBs x (Set.mem_union_right _ (by exact_mod_cast hSX hxS)) hxy.symm).symm
      · exact hSST x hxS y (Set.mem_union_left _ (by exact_mod_cast hyS)) hxy
    · exact hSST x hxS y (Set.mem_union_right _ hy) hxy

end Book

end CGMS

end NextStateValidStateBblue

/-!
### The book algorithm: `nextState` preserves `ValidState`, the `red_step` case

Lean counterpart of the `red_step` case of Isabelle's `next_state_valid`
(built there from `red_step_disjoint_state`/`red_step_RB_state`,
`Book.thy` lines 683–712): when `X`
isn't many-bluish and the central vertex `x := chooseCentralVx X Y` is
`Reddish`, `nextState X Y A Bs = (Neighbours Red x ∩ X, Neighbours Red x
∩ Y, insert x A, Bs)`, and this preserves `ValidState`.
-/

section NextStateValidStateRed

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **The `red_step` case of `next_state` preserves `ValidState`.** Lean
counterpart of Isabelle's `red_step_disjoint_state`/`red_step_RB_state`
(`Book.thy` lines 683–712), combined. -/
theorem nextState_validState_red {X Y A Bs : Finset B.V} (h : B.ValidState X Y A Bs)
    (hterm : ¬ B.TerminationCondition X Y) (hmb : ¬ B.manyBluish X) :
    B.ValidState (X.filter (B.Red.Adj (B.chooseCentralVx X Y)))
      (Y.filter (B.Red.Adj (B.chooseCentralVx X Y))) (insert (B.chooseCentralVx X Y) A) Bs := by
  obtain ⟨⟨hXY, hXA, hXBs, hYA, hYBs, hABs⟩, hAA, hAXY, hBsBsX⟩ := h
  set x := B.chooseCentralVx X Y with hxdef
  set X' := X.filter (B.Red.Adj x) with hX'def
  set Y' := Y.filter (B.Red.Adj x) with hY'def
  have hxX : x ∈ X := B.chooseCentralVx_mem hterm hmb
  have hX'subX : X' ⊆ X := Finset.filter_subset _ _
  have hY'subY : Y' ⊆ Y := Finset.filter_subset _ _
  have hxX' : x ∉ X' := fun hmem => B.Red.irrefl (Finset.mem_filter.mp hmem).2
  have hxY' : x ∉ Y' := fun hmem => B.Red.irrefl (Finset.mem_filter.mp hmem).2
  have hAX : AllEdgesBetween B.Red (↑A : Set B.V) (↑X : Set B.V) :=
    hAXY.mono_right Set.subset_union_left
  have hAY : AllEdgesBetween B.Red (↑A : Set B.V) (↑Y : Set B.V) :=
    hAXY.mono_right Set.subset_union_right
  have hxA : x ∉ A := Finset.disjoint_left.mp hXA hxX
  have hxBs : x ∉ Bs := Finset.disjoint_left.mp hXBs hxX
  refine ⟨⟨(hXY.mono_left hX'subX).mono_right hY'subY,
    Finset.disjoint_insert_right.mpr ⟨hxX', hXA.mono_left hX'subX⟩, hXBs.mono_left hX'subX,
    Finset.disjoint_insert_right.mpr ⟨hxY', hYA.mono_left hY'subY⟩, hYBs.mono_left hY'subY,
    Finset.disjoint_insert_left.mpr ⟨hxBs, hABs⟩⟩, ?_, ?_,
    hBsBsX.mono_right
      (Set.union_subset_union_right _ (Finset.coe_subset.2 hX'subX))⟩
  · intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact absurd rfl huv
    · exact (hAX v hv x hxX (fun h => hxA (h ▸ hv))).symm
    · exact hAX u hu x hxX (fun h => hxA (h ▸ hu))
    · exact hAA u hu v hv huv
  · intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · rcases hv with hv | hv <;> exact (Finset.mem_filter.mp (by exact_mod_cast hv)).2
    · rcases hv with hv | hv
      · exact hAX u hu v (hX'subX (by exact_mod_cast hv)) huv
      · exact hAY u hu v (hY'subY (by exact_mod_cast hv)) huv

end Book

end CGMS

end NextStateValidStateRed

/-!
### The book algorithm: `nextState` preserves `ValidState`, the `density_boost` case

Lean counterpart of the `density_boost` case of Isabelle's `next_state_
valid` (built there from `density_boost_disjoint_state`/`density_boost_
RB_state`, `Book.thy` lines 744–762): when `X` isn't
many-bluish and the central vertex `x := chooseCentralVx X Y` is *not*
`Reddish`, `nextState X Y A Bs = (Neighbours Blue x ∩ X, Neighbours Red
x ∩ Y, A, insert x Bs)`, and this preserves `ValidState`.
-/

section NextStateValidStateBoost

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **The `density_boost` case of `next_state` preserves `ValidState`.**
Lean counterpart of Isabelle's `density_boost_disjoint_state`/`density_
boost_RB_state` (`Book.thy` lines 744–762), combined. -/
theorem nextState_validState_boost {X Y A Bs : Finset B.V} (h : B.ValidState X Y A Bs)
    (hterm : ¬ B.TerminationCondition X Y) (hmb : ¬ B.manyBluish X) :
    B.ValidState (X.filter (B.Blue.Adj (B.chooseCentralVx X Y)))
      (Y.filter (B.Red.Adj (B.chooseCentralVx X Y))) A (insert (B.chooseCentralVx X Y) Bs) := by
  obtain ⟨⟨hXY, hXA, hXBs, hYA, hYBs, hABs⟩, hAA, hAXY, hBsBsX⟩ := h
  set x := B.chooseCentralVx X Y with hxdef
  set X'' := X.filter (B.Blue.Adj x) with hX''def
  set Y' := Y.filter (B.Red.Adj x) with hY'def
  have hxX : x ∈ X := B.chooseCentralVx_mem hterm hmb
  have hX''subX : X'' ⊆ X := Finset.filter_subset _ _
  have hY'subY : Y' ⊆ Y := Finset.filter_subset _ _
  have hxX'' : x ∉ X'' := fun hmem => B.Blue.irrefl (Finset.mem_filter.mp hmem).2
  have hxY' : x ∉ Y' := fun hmem => B.Red.irrefl (Finset.mem_filter.mp hmem).2
  have hBsX : AllEdgesBetween B.Blue (↑Bs : Set B.V) (↑X : Set B.V) :=
    hBsBsX.mono_right Set.subset_union_right
  have hxA : x ∉ A := Finset.disjoint_left.mp hXA hxX
  have hxBs : x ∉ Bs := Finset.disjoint_left.mp hXBs hxX
  refine ⟨⟨(hXY.mono_left hX''subX).mono_right hY'subY, hXA.mono_left hX''subX,
    Finset.disjoint_insert_right.mpr ⟨hxX'', hXBs.mono_left hX''subX⟩, hYA.mono_left hY'subY,
    Finset.disjoint_insert_right.mpr ⟨hxY', hYBs.mono_left hY'subY⟩,
    Finset.disjoint_insert_right.mpr ⟨hxA, hABs⟩⟩, hAA,
    hAXY.mono_right
      (Set.union_subset_union (Finset.coe_subset.2 hX''subX) (Finset.coe_subset.2 hY'subY)),
    ?_⟩
  intro u hu v hv huv
  rw [Finset.mem_coe, Finset.mem_insert] at hu
  rcases hu with rfl | hu
  · rcases hv with hv | hv
    · rw [Finset.mem_coe, Finset.mem_insert] at hv
      rcases hv with hv | hv
      · exact absurd hv.symm huv
      · exact (hBsX v hv x hxX (fun h => hxBs (h ▸ hv))).symm
    · exact (Finset.mem_filter.mp (by exact_mod_cast hv)).2
  · rcases hv with hv | hv
    · rw [Finset.mem_coe, Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact hBsX u hu x hxX huv
      · exact hBsBsX u hu v (Set.mem_union_left _ (by exact_mod_cast hv)) huv
    · exact hBsX u hu v (hX''subX (by exact_mod_cast hv)) huv

end Book

end CGMS

end NextStateValidStateBoost

/-!
### The book algorithm: `nextState` preserves `ValidState`

Lean counterpart of Isabelle's `next_state_valid` (`Book.thy` lines
813–830): `next_state` preserves
`ValidState`, assembling the three per-case facts (`nextState_
validState_bblue`/`_red`/`_boost`) via a
case split against `nextState`'s own `if`/`let` structure — the payoff
of the decision (see the section on `nextState` above) not to
name `big_blue`/`red_step`/`density_boost` as separate inductive
relations first.
-/

section NextStateValidState

namespace CGMS

namespace Book

variable (B : Book)

/-- **`next_state` preserves `ValidState`.** Lean counterpart of
Isabelle's `next_state_valid` (`Book.thy` lines 813–830). -/
theorem nextState_validState {X Y A Bs : Finset B.V}
    (hterm : ¬ B.TerminationCondition X Y) (h : B.ValidState X Y A Bs) :
    B.ValidState (B.nextState X Y A Bs).1 (B.nextState X Y A Bs).2.1
      (B.nextState X Y A Bs).2.2.1 (B.nextState X Y A Bs).2.2.2 := by
  unfold nextState
  split_ifs with hmb
  · exact B.nextState_validState_bblue h
  · dsimp only
    split_ifs with hred
    · exact B.nextState_validState_red h hterm hmb
    · exact B.nextState_validState_boost h hterm hmb

end Book

end CGMS

end NextStateValidState

/-!
### The book algorithm: `stepper` always produces a valid state

Lean counterpart of Isabelle's `valid_state_stepper` (`Book.thy` lines
960–970): `ValidState (stepper
n)` holds for every `n`, by induction — the base case is `validState0`,
and the inductive step case-splits
exactly as `stepper`'s own definition does (frozen / `degreeReg` /
`nextState`), invoking `degreeReg_validState` or `nextState_validState` as needed. The
"frozen" branch is immediate (nothing changes).
-/

section ValidStateStepper

namespace CGMS

namespace Book

variable (B : Book)

/-- **`stepper n` is always a valid state.** Lean counterpart of
Isabelle's `valid_state_stepper` (`Book.thy` lines 960–970). -/
theorem validState_stepper (n : ℕ) :
    B.ValidState (B.stepper n).1 (B.stepper n).2.1 (B.stepper n).2.2.1 (B.stepper n).2.2.2 := by
  induction n with
  | zero => exact B.validState0
  | succ m ih =>
    unfold stepper
    dsimp only
    split_ifs with hterm heven
    · exact ih
    · exact B.degreeReg_validState ih
    · exact B.nextState_validState hterm ih

end Book

end CGMS

end ValidStateStepper
