/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P000
public import LeanPool.ErdosNesetril.Replay.RowMoves000325.P002
public import LeanPool.ErdosNesetril.Replay.RowCheck000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block004.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block016Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock017.B0004
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block017.Rows1
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block017.Rows2
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block017.Rows3
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block017.Rows4

/-! Check gluing witnesses and assemble the verified table for block 017. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block017



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block017.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block017.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block017.Rows056From000.Row057From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row033From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row034From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row035From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row036From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row037From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row038From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows032From000.Row039From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row040From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row041From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row042From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row043From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row044From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row045From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row046From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows040From000.Row047From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row048From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row049From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row050From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row051From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row052From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row053From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row054From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows048From000.Row055From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows056From000.Row056From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block017.Rows056From000.Row057From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block017.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block017.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block017.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block017.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block017

end
