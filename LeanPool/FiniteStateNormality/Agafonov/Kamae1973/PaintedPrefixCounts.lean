/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.StagePaint
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.TypicalWordExpectation
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Counting internal starts in a painted prefix

Kamae (1973), Theorem 3.
-/

@[expose] public section



namespace Agafonov.Kamae1973
open scoped BigOperators
noncomputable section

private theorem card_filter_range_eq_countP (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert,
          List.range_succ, ih, hp]

/-- The target word occurs at the given start relative to the stage.
Kamae (1973), Theorem 3. -/
def stageHit {b r : ℕ} (x : ℕ → Fin b) (a : ℕ)
    (w : Fin r → Fin b) (i : ℕ) : Prop :=
  prefixList (fun j => x (a + (i + j))) r = List.ofFn w

/-- Decide whether a prescribed word occurs at a finite stage position. -/
local instance stageHitDecidable {b r : ℕ}
    (x : ℕ → Fin b) (a : ℕ) (w : Fin r → Fin b) :
    DecidablePred (stageHit x a w) := by
  intro i
  unfold stageHit
  exact Classical.propDecidable _

/-- Count occurrences by filtering the interval's start positions.
Kamae (1973), Theorem 3. -/
theorem intervalWordCount_eq_filter_card
    {b r : ℕ} (x : ℕ → Fin b) (a s : ℕ) (w : Fin r → Fin b) :
    intervalWordCount x a s (List.ofFn w) =
      ((Finset.range s).filter (stageHit x a w)).card := by
  unfold intervalWordCount wordCount
  rw [← card_filter_range_eq_countP]
  apply congrArg Finset.card
  ext i
  simp [stageHit]

/-- Adding start positions increases the hit count by at most the number added.
Kamae (1973), Theorem 3. -/
theorem filtered_card_bounds_real
    {α : Type*}
    (small large : Finset α) (hsub : small ⊆ large)
    (p : α → Prop) [DecidablePred p] :
    (((small.filter p).card : ℕ) : ℝ) ≤
        (((large.filter p).card : ℕ) : ℝ) ∧
      (((large.filter p).card : ℕ) : ℝ) ≤
        (((small.filter p).card : ℕ) : ℝ) +
          (((large.card - small.card : ℕ) : ℕ) : ℝ) := by
  classical
  have hfilter : small.filter p ⊆ large.filter p := by
    intro i hi
    have hiData := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hsub hiData.1, hiData.2⟩
  have hcover :
      large.filter p ⊆ small.filter p ∪ (large \ small) := by
    intro i hi
    have hiData := Finset.mem_filter.mp hi
    by_cases hismall : i ∈ small
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hismall, hiData.2⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨hiData.1, hismall⟩)
  have hlowerNat : (small.filter p).card ≤ (large.filter p).card :=
    Finset.card_le_card hfilter
  have hupperNat :
      (large.filter p).card ≤
        (small.filter p).card + (large.card - small.card) := by
    calc
      (large.filter p).card ≤
          (small.filter p ∪ (large \ small)).card :=
        Finset.card_le_card hcover
      _ ≤ (small.filter p).card + (large \ small).card :=
        Finset.card_union_le _ _
      _ = (small.filter p).card + (large.card - small.card) := by
        rw [Finset.card_sdiff_of_subset hsub]
  constructor
  · exact Nat.cast_le.mpr hlowerNat
  · rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hupperNat

private theorem ofFn_drop_take_eq_window
    {A : Type*} {L r : ℕ} (u : Fin L → A)
    (j : Fin (L + 1 - r)) :
    ((List.ofFn u).drop j.val).take r =
      List.ofFn (fun k : Fin r =>
        u ⟨j.val + k.val, by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro n hnLeft hnRight
    simp [List.getElem_take, List.getElem_drop]

/-- A selected slot in a complete macroblock of the stage prefix.
Kamae (1973), Theorem 3. -/
abbrev PrefixBlockIndex (K Q : ℕ) :=
  Fin K × Fin (Q - 1)

/-- Index of a selected block and a window starting inside that block. -/
abbrev PrefixInternalIndex (K Q L r : ℕ) :=
  PrefixBlockIndex K Q × Fin (L + 1 - r)

/-- Include a macroblock index from the prefix into the full stage. -/
def prefixMacroLift {K H : ℕ}
    (hKH : K ≤ H) (m : Fin K) : Fin H :=
  ⟨m.val, lt_of_lt_of_le m.isLt hKH⟩

/-- Regard a prefix block as a selected block of the full stage.
Kamae (1973), Theorem 3. -/
def prefixBlockLift {K H Q : ℕ}
    (hKH : K ≤ H) (j : PrefixBlockIndex K Q) : SelectedBlock H Q :=
  ⟨prefixMacroLift hKH j.1, j.2⟩

/-- Include an internal prefix window into the full stage. -/
def prefixInternalCell {K H Q L r : ℕ}
    (hKH : K ≤ H) (hr : 1 ≤ r)
    (z : PrefixInternalIndex K Q L r) : SelectedCell H Q L :=
  ⟨prefixMacroLift hKH z.1.1, z.1.2,
    ⟨z.2.val, by
      have hz := z.2.isLt
      omega⟩⟩

private def prefixShiftCell {K H Q L r : ℕ}
    (hKH : K ≤ H) (z : PrefixInternalIndex K Q L r)
    (k : Fin r) : SelectedCell H Q L :=
  ⟨prefixMacroLift hKH z.1.1, z.1.2,
    ⟨z.2.val + k.val, by
      have hz := z.2.isLt
      have hk := k.isLt
      omega⟩⟩

/-- Stream offset at which an internal prefix window begins. -/
def prefixInternalOffset
    (M L : ℕ) {K H Q r : ℕ}
    (offset : Fin H → Fin L) (hKH : K ≤ H) (hr : 1 ≤ r)
    (z : PrefixInternalIndex K Q L r) : ℕ :=
  selectedCellOffset M L offset (prefixInternalCell hKH hr z)

private def prefixInternalHit
    {b K H Q L r : ℕ}
    (label : SelectedBlock H Q → Fin L → Fin b)
    (hKH : K ≤ H) (w : Fin r → Fin b)
    (z : PrefixInternalIndex K Q L r) : Prop :=
  ((List.ofFn (label (prefixBlockLift hKH z.1))).drop z.2.val).take r =
    List.ofFn w

private instance prefixInternalHitDecidable
    {b K H Q L r : ℕ}
    (label : SelectedBlock H Q → Fin L → Fin b)
    (hKH : K ≤ H) (w : Fin r → Fin b) :
    DecidablePred (prefixInternalHit label hKH w) := by
  intro z
  unfold prefixInternalHit
  exact Classical.propDecidable _

/-- The stage-relative starts contained in selected blocks of the complete prefix.
Kamae (1973), Theorem 3. -/
def prefixInternalStartSet
    (M L : ℕ) {K H Q r : ℕ}
    (offset : Fin H → Fin L) (hKH : K ≤ H) (hr : 1 ≤ r) :
    Finset ℕ :=
  (Finset.univ : Finset (PrefixInternalIndex K Q L r)).image
    (prefixInternalOffset M L offset hKH hr)

private theorem prefixInternalCell_injective
    {K H Q L r : ℕ} (hKH : K ≤ H) (hr : 1 ≤ r)
    {z z' : PrefixInternalIndex K Q L r}
    (h : prefixInternalCell hKH hr z = prefixInternalCell hKH hr z') :
    z = z' := by
  apply Prod.ext
  · apply Prod.ext
    · apply Fin.ext
      simpa [prefixInternalCell, prefixMacroLift] using
        congrArg (fun c : SelectedCell H Q L => c.«macro».val) h
    · apply Fin.ext
      simpa [prefixInternalCell] using
        congrArg (fun c : SelectedCell H Q L => c.slot.val) h
  · apply Fin.ext
    simpa [prefixInternalCell] using
      congrArg (fun c : SelectedCell H Q L => c.cell.val) h

private theorem prefixInternalOffset_injective
    (M L Q K H r : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q)
    (hM : M = Q * L) (offset : Fin H → Fin L)
    (hKH : K ≤ H) (hr : 1 ≤ r) :
    Function.Injective
      (prefixInternalOffset M L offset hKH hr :
        PrefixInternalIndex K Q L r → ℕ) := by
  intro z z' h
  apply prefixInternalCell_injective hKH hr
  exact selectedCellOffset_injective M L Q H hL hQ hM offset h

private theorem prefixShiftCell_offset
    (M L : ℕ) {K H Q r : ℕ}
    (offset : Fin H → Fin L) (hKH : K ≤ H) (hr : 1 ≤ r)
    (z : PrefixInternalIndex K Q L r) (k : Fin r) :
    selectedCellOffset M L offset (prefixShiftCell hKH z k) =
      prefixInternalOffset M L offset hKH hr z + k.val := by
  simp [prefixShiftCell, prefixInternalOffset, prefixInternalCell,
    selectedCellOffset, prefixMacroLift, Nat.add_assoc]

@[simp] private theorem prefixShiftCell_toBlock
    {K H Q L r : ℕ} (hKH : K ≤ H)
    (z : PrefixInternalIndex K Q L r) (k : Fin r) :
    (prefixShiftCell hKH z k).toBlock = prefixBlockLift hKH z.1 := by
  rfl

private theorem finApply_eq_of_val_eq
    {A : Type*} {n i j : ℕ} (f : Fin n → A)
    (hi : i < n) (hj : j < n) (hij : i = j) :
    f ⟨i, hi⟩ = f ⟨j, hj⟩ := by
  apply congrArg f
  apply Fin.ext
  exact hij

private theorem selectedCellRemainder_lt_for_prefix
    (L Q H : ℕ) (hQ : 2 ≤ Q)
    (offset : Fin H → Fin L) (z : SelectedCell H Q L) :
    (offset z.«macro» : ℕ) + (z.slot : ℕ) * L + (z.cell : ℕ) <
      Q * L := by
  have hslotCell :
      (z.slot : ℕ) * L + (z.cell : ℕ) < (Q - 1) * L := by
    calc
      (z.slot : ℕ) * L + (z.cell : ℕ) <
          (z.slot : ℕ) * L + L :=
        Nat.add_lt_add_left z.cell.isLt _
      _ = ((z.slot : ℕ) + 1) * L := by
        rw [Nat.add_mul, one_mul]
      _ ≤ (Q - 1) * L :=
        Nat.mul_le_mul_right L (Nat.succ_le_of_lt z.slot.isLt)
  calc
    (offset z.«macro» : ℕ) + (z.slot : ℕ) * L + (z.cell : ℕ) =
        (offset z.«macro» : ℕ) +
          ((z.slot : ℕ) * L + (z.cell : ℕ)) :=
      Nat.add_assoc _ _ _
    _ < L + ((z.slot : ℕ) * L + (z.cell : ℕ)) :=
      Nat.add_lt_add_right (offset z.«macro»).isLt _
    _ < L + (Q - 1) * L :=
      Nat.add_lt_add_left hslotCell _
    _ = (1 + (Q - 1)) * L := by
      rw [Nat.add_mul, one_mul]
    _ = Q * L := by
      have hQsub : 1 + (Q - 1) = Q := by omega
      rw [hQsub]

private theorem selectedCellOffset_lt_completePrefix
    (M L Q H K s : ℕ) (hQ : 2 ≤ Q) (hM : M = Q * L)
    (offset : Fin H → Fin L) (z : SelectedCell H Q L)
    (hzK : (z.«macro» : ℕ) < K) (hKM : K * M ≤ s) :
    selectedCellOffset M L offset z < s := by
  have hrem :
      (offset z.«macro» : ℕ) + (z.slot : ℕ) * L + (z.cell : ℕ) < M := by
    rw [hM]
    exact selectedCellRemainder_lt_for_prefix L Q H hQ offset z
  calc
    selectedCellOffset M L offset z =
        (z.«macro» : ℕ) * M +
          ((offset z.«macro» : ℕ) + (z.slot : ℕ) * L +
            (z.cell : ℕ)) := by
      simp [selectedCellOffset, Nat.add_assoc]
    _ < (z.«macro» : ℕ) * M + M :=
      Nat.add_lt_add_left hrem _
    _ = ((z.«macro» : ℕ) + 1) * M := by
      rw [Nat.add_mul, one_mul]
    _ ≤ K * M :=
      Nat.mul_le_mul_right M (Nat.succ_le_of_lt hzK)
    _ ≤ s := hKM

/-- The internal starts fit in the physical prefix.
Kamae (1973), Theorem 3. -/
theorem prefixInternalStartSet_subset_range
    (M L Q K H r s : ℕ) (hQ : 2 ≤ Q) (hM : M = Q * L)
    (offset : Fin H → Fin L) (hKH : K ≤ H) (hr : 1 ≤ r)
    (hKM : K * M ≤ s) :
    prefixInternalStartSet (Q := Q) M L offset hKH hr ⊆ Finset.range s := by
  classical
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨z, _hz, rfl⟩
  apply Finset.mem_range.mpr
  apply selectedCellOffset_lt_completePrefix M L Q H K s
    hQ hM offset (prefixInternalCell hKH hr z)
  · simp [prefixInternalCell, prefixMacroLift]
  · exact hKM

/-- Count all complete selected blocks times the internal starts per block.
Kamae (1973), Theorem 3. -/
theorem prefixInternalStartSet_card
    (M L Q K H r : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q)
    (hM : M = Q * L) (offset : Fin H → Fin L)
    (hKH : K ≤ H) (hr : 1 ≤ r) :
    (prefixInternalStartSet (Q := Q) M L offset hKH hr).card =
      K * (Q - 1) * (L + 1 - r) := by
  classical
  unfold prefixInternalStartSet
  rw [Finset.card_image_of_injective _
    (prefixInternalOffset_injective M L Q K H r
      hL hQ hM offset hKH hr)]
  simp [PrefixInternalIndex, PrefixBlockIndex, Nat.mul_assoc]

private theorem stage_window_eq_label_slice
    {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    {K r : ℕ} (hKH : K ≤ data.macroblocks) (hr : 1 ≤ r)
    (z : PrefixInternalIndex K param.blocksPerMacro
      param.blockLength r) :
    prefixList
        (fun n => x (a +
          (prefixInternalOffset param.macroLength param.blockLength
            data.offsets hKH hr z + n))) r =
      ((List.ofFn (data.labels (prefixBlockLift hKH z.1))).drop z.2.val).take r := by
  have hpoint (k : Fin r) :
      x (a +
          (prefixInternalOffset param.macroLength param.blockLength
            data.offsets hKH hr z + k.val)) =
        data.labels (prefixBlockLift hKH z.1)
          ⟨z.2.val + k.val, by
            have hz := z.2.isLt
            have hk := k.isLt
            omega⟩ := by
    have hsumlt :
        prefixInternalOffset param.macroLength param.blockLength
            data.offsets hKH hr z + k.val < T := by
      rw [← prefixShiftCell_offset param.macroLength param.blockLength
        data.offsets hKH hr z k]
      exact selectedCellOffset_lt_stage data (prefixShiftCell hKH z k)
    have hpainted :
        data.stageWord filler
            ⟨prefixInternalOffset param.macroLength param.blockLength
                data.offsets hKH hr z + k.val, hsumlt⟩ =
          data.labels (prefixShiftCell hKH z k).toBlock
            (prefixShiftCell hKH z k).cell := by
      calc
        data.stageWord filler
            ⟨prefixInternalOffset param.macroLength param.blockLength
                data.offsets hKH hr z + k.val, hsumlt⟩ =
          data.stageWord filler
            ⟨selectedCellOffset param.macroLength param.blockLength
                data.offsets (prefixShiftCell hKH z k),
              selectedCellOffset_lt_stage data (prefixShiftCell hKH z k)⟩ := by
            exact finApply_eq_of_val_eq (data.stageWord filler) hsumlt
              (selectedCellOffset_lt_stage data (prefixShiftCell hKH z k))
              (prefixShiftCell_offset param.macroLength param.blockLength
                data.offsets hKH hr z k).symm
        _ = data.labels (prefixShiftCell hKH z k).toBlock
              (prefixShiftCell hKH z k).cell :=
          data.stageWord_selected filler (prefixShiftCell hKH z k)
    have hstage :=
      (hx ⟨prefixInternalOffset param.macroLength param.blockLength
        data.offsets hKH hr z + k.val, hsumlt⟩).trans hpainted
    simpa [prefixShiftCell, prefixBlockLift, prefixMacroLift,
      SelectedCell.toBlock] using hstage
  calc
    prefixList
        (fun n => x (a +
          (prefixInternalOffset param.macroLength param.blockLength
            data.offsets hKH hr z + n))) r =
      List.ofFn (fun k : Fin r =>
        data.labels (prefixBlockLift hKH z.1)
          ⟨z.2.val + k.val, by
            have hz := z.2.isLt
            have hk := k.isLt
            omega⟩) := by
        unfold prefixList
        apply congrArg List.ofFn
        funext k
        exact hpoint k
    _ = ((List.ofFn
          (data.labels (prefixBlockLift hKH z.1))).drop z.2.val).take r := by
      symm
      simpa using
        (ofFn_drop_take_eq_window
          (data.labels (prefixBlockLift hKH z.1)) z.2)

private theorem prefixInternalHit_iff_stageHit
    {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    {K r : ℕ} (hKH : K ≤ data.macroblocks) (hr : 1 ≤ r)
    (w : Fin r → Fin b)
    (z : PrefixInternalIndex K param.blocksPerMacro
      param.blockLength r) :
    stageHit x a w
        (prefixInternalOffset param.macroLength param.blockLength
          data.offsets hKH hr z) ↔
      prefixInternalHit data.labels hKH w z := by
  unfold stageHit prefixInternalHit
  rw [stage_window_eq_label_slice data filler x hx hKH hr z]

private theorem internalOccurrenceCount_cast_sum_private
    {b L r : ℕ} (u : Fin L → Fin b) (w : Fin r → Fin b) :
    (internalOccurrenceCount u w : ℝ) =
      ∑ j : Fin (L + 1 - r),
        if ((List.ofFn u).drop j.val).take r = List.ofFn w
        then (1 : ℝ) else 0 := by
  classical
  unfold internalOccurrenceCount
  calc
    (((Finset.univ : Finset (Fin (L + 1 - r))).filter fun j =>
        ((List.ofFn u).drop j.val).take r = List.ofFn w).card : ℝ) =
      ∑ j ∈ ((Finset.univ : Finset (Fin (L + 1 - r))).filter fun j =>
        ((List.ofFn u).drop j.val).take r = List.ofFn w),
        (1 : ℝ) := by simp
    _ = ∑ j : Fin (L + 1 - r),
        if ((List.ofFn u).drop j.val).take r = List.ofFn w
        then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]

private theorem prefixInternalHitSet_cast_card_eq_sum
    {b K H Q L r : ℕ}
    (label : SelectedBlock H Q → Fin L → Fin b)
    (hKH : K ≤ H) (w : Fin r → Fin b) :
    ((((Finset.univ : Finset (PrefixInternalIndex K Q L r)).filter
      (prefixInternalHit label hKH w)).card : ℕ) : ℝ) =
      ∑ j : PrefixBlockIndex K Q,
        (internalOccurrenceCount (label (prefixBlockLift hKH j)) w : ℝ) := by
  classical
  calc
    ((((Finset.univ : Finset (PrefixInternalIndex K Q L r)).filter
        (prefixInternalHit label hKH w)).card : ℕ) : ℝ) =
      ∑ z ∈ ((Finset.univ : Finset (PrefixInternalIndex K Q L r)).filter
        (prefixInternalHit label hKH w)), (1 : ℝ) := by simp
    _ = ∑ z : PrefixInternalIndex K Q L r,
        if prefixInternalHit label hKH w z then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ j : PrefixBlockIndex K Q,
        ∑ c : Fin (L + 1 - r),
          if prefixInternalHit label hKH w (j, c)
          then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ j : PrefixBlockIndex K Q,
        (internalOccurrenceCount (label (prefixBlockLift hKH j)) w : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [internalOccurrenceCount_cast_sum_private]
      apply Finset.sum_congr rfl
      intro c _
      unfold prefixInternalHit
      by_cases h : ((List.ofFn (label (prefixBlockLift hKH j))).drop c.val).take r = List.ofFn w
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]

private theorem card_filter_image_of_injective
    {D E : Type*} [Fintype D] [DecidableEq E]
    (f : D → E) (hf : Function.Injective f)
    (p : D → Prop) (q : E → Prop)
    [DecidablePred p] [DecidablePred q]
    (hiff : ∀ d, q (f d) ↔ p d) :
    ((((Finset.univ : Finset D).image f).filter q).card) =
      ((Finset.univ : Finset D).filter p).card := by
  classical
  have hset :
      ((Finset.univ : Finset D).filter p).image f =
        ((Finset.univ : Finset D).image f).filter q := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hdData := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩,
          (hiff d).2 hdData.2⟩
    · intro hy
      have hyData := Finset.mem_filter.mp hy
      rcases Finset.mem_image.mp hyData.1 with ⟨d, _hd, rfl⟩
      exact Finset.mem_image.mpr
        ⟨d, Finset.mem_filter.mpr
          ⟨Finset.mem_univ d, (hiff d).1 hyData.2⟩, rfl⟩
  rw [← hset, Finset.card_image_of_injective _ hf]

/-- Internal hits in the prefix sum to the per-block occurrence counts.
Kamae (1973), Theorem 3. -/
theorem prefixInternalHitCount_eq
    {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    {K r : ℕ} (hKH : K ≤ data.macroblocks) (hr : 1 ≤ r)
    (w : Fin r → Fin b) :
    ((((prefixInternalStartSet (Q := param.blocksPerMacro) param.macroLength param.blockLength
        data.offsets hKH hr).filter (stageHit x a w)).card : ℕ) : ℝ) =
      ∑ j : PrefixBlockIndex K param.blocksPerMacro,
        (internalOccurrenceCount
          (data.labels (prefixBlockLift hKH j)) w : ℝ) := by
  classical
  have hL : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hinj :
      Function.Injective
        (prefixInternalOffset param.macroLength param.blockLength
          data.offsets hKH hr :
          PrefixInternalIndex K param.blocksPerMacro
            param.blockLength r → ℕ) :=
    prefixInternalOffset_injective
      param.macroLength param.blockLength param.blocksPerMacro
      K data.macroblocks r hL param.two_le_blocksPerMacro
      param.macro_eq data.offsets hKH hr
  unfold prefixInternalStartSet
  have hcard :=
    card_filter_image_of_injective
      (prefixInternalOffset param.macroLength param.blockLength
        data.offsets hKH hr) hinj
      (prefixInternalHit data.labels hKH w)
      (stageHit x a w)
      (fun z =>
        prefixInternalHit_iff_stageHit
          data filler x hx hKH hr w z)
  rw [hcard]
  exact prefixInternalHitSet_cast_card_eq_sum data.labels hKH w

end

end Agafonov.Kamae1973
