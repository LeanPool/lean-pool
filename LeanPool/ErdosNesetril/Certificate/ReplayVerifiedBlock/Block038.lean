/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block038.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block033Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block038.Rows1
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block038.Rows2
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block038.Rows3
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block038.Rows4

/-! Assemble the checked gluing rows and exact coefficients of block 38. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block038



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block038.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block038.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block038.Row000From000,
  EN.Certificate.ReplayGluingRows.Block038.Row001From000,
  EN.Certificate.ReplayGluingRows.Block038.Row002From000,
  EN.Certificate.ReplayGluingRows.Block038.Row003From000,
  EN.Certificate.ReplayGluingRows.Block038.Row004From000,
  EN.Certificate.ReplayGluingRows.Block038.Row005From000,
  EN.Certificate.ReplayGluingRows.Block038.Row006From000,
  EN.Certificate.ReplayGluingRows.Block038.Row007From000,
  EN.Certificate.ReplayGluingRows.Block038.Row008From000,
  EN.Certificate.ReplayGluingRows.Block038.Row009From000,
  EN.Certificate.ReplayGluingRows.Block038.Row010From000,
  EN.Certificate.ReplayGluingRows.Block038.Row011From000,
  EN.Certificate.ReplayGluingRows.Block038.Row012From000,
  EN.Certificate.ReplayGluingRows.Block038.Row013From000,
  EN.Certificate.ReplayGluingRows.Block038.Row014From000,
  EN.Certificate.ReplayGluingRows.Block038.Row015From000,
  EN.Certificate.ReplayGluingRows.Block038.Row016From000,
  EN.Certificate.ReplayGluingRows.Block038.Row017From000,
  EN.Certificate.ReplayGluingRows.Block038.Row018From000,
  EN.Certificate.ReplayGluingRows.Block038.Row019From000,
  EN.Certificate.ReplayGluingRows.Block038.Row020From000,
  EN.Certificate.ReplayGluingRows.Block038.Row021From000,
  EN.Certificate.ReplayGluingRows.Block038.Row022From000,
  EN.Certificate.ReplayGluingRows.Block038.Row023From000,
  EN.Certificate.ReplayGluingRows.Block038.Row024From000,
  EN.Certificate.ReplayGluingRows.Block038.Row025From000,
  EN.Certificate.ReplayGluingRows.Block038.Row026From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block038.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block038.Row026From000OK j hupper


theorem flagPresent (i : Fin block.flags.size) : (decodeFlag root block.flags[i.val]).isSome := by
  obtain ⟨F, G, hF, hG, h⟩ := cellsOK i i le_rfl
  simp [hF]

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  (decodeFlag root block.flags[i.val]).get (flagPresent i)

theorem decode_eq (i : Fin block.flags.size) : decodeFlag root block.flags[i.val] = some (flags
    i) :=
  (Option.some_get (flagPresent i)).symm

theorem keys_eq (i j : Fin block.flags.size) (hupper : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) := by
  obtain ⟨F, G, hf, hg, hkeys⟩ := cellsOK i j hupper
  rw [decode_eq i, Option.some.injEq] at hf
  rw [decode_eq j, Option.some.injEq] at hg
  rw [hf, hg]
  exact hkeys



theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block038.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block038.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block038.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block038.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block038

end
