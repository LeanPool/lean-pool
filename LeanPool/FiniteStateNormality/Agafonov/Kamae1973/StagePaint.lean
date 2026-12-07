/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteStageAssignment
public import Mathlib.Logic.Function.Basic

/-!
# Painting selected blocks into a finite stage

Selected block labels are placed at their physical cells, and all remaining
coordinates receive a fixed filler. This is the deterministic filling step in
Kamae (1973), Theorem 3, finite painting construction.
-/

@[expose] public section



namespace Agafonov.Kamae1973

noncomputable section

/-- A cell inside a selected block, indexed by macroblock, slot, and within-block
coordinate. This is the cell indexing used in Kamae (1973), Theorem 3, finite
painting construction. -/
structure SelectedCell (H Q L : ℕ) where
  /-- Macroblock containing the selected cell. -/
  «macro» : Fin H
  /-- Selected block containing the cell within its macroblock. -/
  slot : Fin (Q - 1)
  /-- Offset of a cell within its selected block. -/
  cell : Fin L
deriving DecidableEq, Fintype

/-- Forgetting the within-block coordinate gives the selected block containing
the cell. This is the block projection in Kamae (1973), Theorem 3, finite
painting construction. -/
def SelectedCell.toBlock {H Q L : ℕ}
    (z : SelectedCell H Q L) : SelectedBlock H Q :=
  ⟨z.«macro», z.slot⟩

/-- The physical offset of a selected cell from the beginning of its stage.
This is the macroblock-slot placement in Kamae (1973), Theorem 3, finite
painting construction. -/
def selectedCellOffset (M L : ℕ) {H Q : ℕ}
    (offset : Fin H → Fin L) (z : SelectedCell H Q L) : ℕ :=
  z.«macro» * M + offset z.«macro» + z.slot * L + z.cell

/-- A sequence extends a finite stage word at the interval beginning at `a`.
This is the interval-extension relation used in Kamae (1973), Theorem 3,
finite painting construction. -/
def ExtendsInterval {A : Type*} (a : ℕ) {T : ℕ}
    (u : Fin T → A) (x : ℕ → A) : Prop :=
  ∀ i : Fin T, x (a + i) = u i

/-- Paint the assigned labels on selected cells and use `filler` elsewhere.
This is the deterministic gap-filling construction in Kamae (1973), Theorem 3,
finite painting construction. -/
noncomputable def StageAssignmentData.stageWord {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b) : Fin T → Fin b :=
  fun i =>
    @dite _
      (∃ z : SelectedCell data.macroblocks
          param.blocksPerMacro param.blockLength,
        selectedCellOffset param.macroLength param.blockLength
          data.offsets z = i)
      (Classical.propDecidable _)
      (fun h =>
        let z := Classical.choose h
        data.labels z.toBlock z.cell)
      (fun _ => filler)

private theorem selectedCellRemainder_lt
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

private theorem quotient_mul_add_small
    (m M r : ℕ) (hM : 0 < M) (hr : r < M) :
    (m * M + r) / M = m := by
  calc
    (m * M + r) / M = (r + M * m) / M := by
      rw [Nat.add_comm, Nat.mul_comm m M]
    _ = r / M + m := Nat.add_mul_div_left r m hM
    _ = m := by
      rw [Nat.div_eq_of_lt hr, Nat.zero_add]

/-- Distinct selected cells occupy distinct physical positions. The proof uses
the macroblock quotient and then the within-block quotient from Kamae (1973),
Theorem 3, finite painting construction. -/
theorem selectedCellOffset_injective
    (M L Q H : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q)
    (hM : M = Q * L) (offset : Fin H → Fin L) :
    Function.Injective (selectedCellOffset (Q := Q) M L offset) := by
  intro z w hoff
  rcases z with ⟨zm, zs, zc⟩
  rcases w with ⟨wm, ws, wc⟩
  let rz : ℕ := (offset zm : ℕ) + (zs : ℕ) * L + (zc : ℕ)
  let rk : ℕ := (offset wm : ℕ) + (ws : ℕ) * L + (wc : ℕ)
  have hMpos : 0 < M := by
    rw [hM]
    exact Nat.mul_pos (by omega) hL
  have hrz : rz < M := by
    rw [hM]
    simpa [rz] using
      selectedCellRemainder_lt L Q H hQ offset
        (⟨zm, zs, zc⟩ : SelectedCell H Q L)
  have hrk : rk < M := by
    rw [hM]
    simpa [rk] using
      selectedCellRemainder_lt L Q H hQ offset
        (⟨wm, ws, wc⟩ : SelectedCell H Q L)
  have hbase :
      (zm : ℕ) * M + rz = (wm : ℕ) * M + rk := by
    simpa [selectedCellOffset, rz, rk, Nat.add_assoc] using hoff
  have hmval : (zm : ℕ) = (wm : ℕ) := by
    calc
      (zm : ℕ) = ((zm : ℕ) * M + rz) / M :=
        (quotient_mul_add_small (zm : ℕ) M rz hMpos hrz).symm
      _ = ((wm : ℕ) * M + rk) / M :=
        congrArg (fun n => n / M) hbase
      _ = (wm : ℕ) :=
        quotient_mul_add_small (wm : ℕ) M rk hMpos hrk
  have hm : zm = wm := Fin.ext hmval
  subst wm
  have hrem : rz = rk := Nat.add_left_cancel hbase
  have htail :
      (zs : ℕ) * L + (zc : ℕ) =
        (ws : ℕ) * L + (wc : ℕ) := by
    have hsplit :
        (offset zm : ℕ) + ((zs : ℕ) * L + (zc : ℕ)) =
          (offset zm : ℕ) + ((ws : ℕ) * L + (wc : ℕ)) := by
      simpa only [rz, rk, Nat.add_assoc] using hrem
    exact Nat.add_left_cancel hsplit
  have hsval : (zs : ℕ) = (ws : ℕ) := by
    calc
      (zs : ℕ) = ((zs : ℕ) * L + (zc : ℕ)) / L :=
        (quotient_mul_add_small (zs : ℕ) L (zc : ℕ) hL zc.isLt).symm
      _ = ((ws : ℕ) * L + (wc : ℕ)) / L :=
        congrArg (fun n => n / L) htail
      _ = (ws : ℕ) :=
        quotient_mul_add_small (ws : ℕ) L (wc : ℕ) hL wc.isLt
  have hs : zs = ws := Fin.ext hsval
  subst ws
  have hcval : (zc : ℕ) = (wc : ℕ) :=
    Nat.add_left_cancel htail
  have hc : zc = wc := Fin.ext hcval
  subst wc
  rfl

private theorem selectedCellOffset_lt_macroblocks
    (M L Q H : ℕ) (hQ : 2 ≤ Q) (hM : M = Q * L)
    (offset : Fin H → Fin L) (z : SelectedCell H Q L) :
    selectedCellOffset M L offset z < H * M := by
  have hrem :
      (offset z.«macro» : ℕ) + (z.slot : ℕ) * L + (z.cell : ℕ) < M := by
    rw [hM]
    exact selectedCellRemainder_lt L Q H hQ offset z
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
    _ ≤ H * M :=
      Nat.mul_le_mul_right M (Nat.succ_le_of_lt z.«macro».isLt)

/-- Every selected cell belongs to the complete-macroblock prefix of the stage,
hence lies before the stage endpoint. This is the containment assertion in
Kamae (1973), Theorem 3, finite painting construction. -/
theorem selectedCellOffset_lt_stage {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (z : SelectedCell data.macroblocks
      param.blocksPerMacro param.blockLength) :
    selectedCellOffset param.macroLength param.blockLength
      data.offsets z < T := by
  have hwithin :
      selectedCellOffset param.macroLength param.blockLength
          data.offsets z <
        data.macroblocks * param.macroLength :=
    selectedCellOffset_lt_macroblocks
      param.macroLength param.blockLength param.blocksPerMacro
      data.macroblocks param.two_le_blocksPerMacro param.macro_eq
      data.offsets z
  have hcomplete :
      data.macroblocks * param.macroLength ≤ T := by
    rw [data.macroblocks_eq]
    exact Nat.div_mul_le_self T param.macroLength
  exact lt_of_lt_of_le hwithin hcomplete

/-- At every selected cell, the painted stage word returns its prescribed
label. Injectivity makes the existential witness chosen by `stageWord` unique.
This is the assigned-block identity in Kamae (1973), Theorem 3, finite painting
construction. -/
theorem StageAssignmentData.stageWord_selected {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b)
    (z : SelectedCell data.macroblocks
      param.blocksPerMacro param.blockLength) :
    data.stageWord filler
      ⟨selectedCellOffset param.macroLength param.blockLength
          data.offsets z,
        selectedCellOffset_lt_stage data z⟩ =
      data.labels z.toBlock z.cell := by
  classical
  have hL : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hhit :
      ∃ y : SelectedCell data.macroblocks
          param.blocksPerMacro param.blockLength,
        selectedCellOffset param.macroLength param.blockLength
            data.offsets y =
          (⟨selectedCellOffset param.macroLength param.blockLength
              data.offsets z,
            selectedCellOffset_lt_stage data z⟩ : Fin T) := by
    exact ⟨z, rfl⟩
  have hchosen : Classical.choose hhit = z := by
    apply selectedCellOffset_injective
      param.macroLength param.blockLength param.blocksPerMacro
      data.macroblocks hL param.two_le_blocksPerMacro param.macro_eq
      data.offsets
    simpa using Classical.choose_spec hhit
  unfold StageAssignmentData.stageWord
  rw [dite_eq_left hhit, hchosen]

end

end Agafonov.Kamae1973
