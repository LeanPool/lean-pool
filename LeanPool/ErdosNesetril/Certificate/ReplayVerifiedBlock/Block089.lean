/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block081Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock089.B0001

/-! Check gluing witnesses and assemble the verified table for block 089. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock089.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows024From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01295 v02051;v07047 v08635 v09748 v09880;v02547 v02683;v05430 v09529 \
    v06237 v09662;v02536 v02704;v05418 v09515 v06216 v09641;v02545 v02668;v05437 v09530 v06244 v09\
    655;v05423 v09522 v06223 v09648;v07614 v12786 v10302 v13513"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v01295/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove23 v02051/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove43;v07047/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v08635/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v09748/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v09880/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v02547/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02683/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v05430/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v0952\
    9/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    03 v06237/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove135 v09662/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove160;v02536/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove7 v02704/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove35;v05418/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove73 v09515/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v06216/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v09641/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v02545/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02668/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v05437/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v09530/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v0\
    6244/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve135 v09655/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove160;v05423/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove73 v09522/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove103 v06223/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove135 v09648/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove160;v07614/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v12786/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v10302/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v13513/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1 = true

theorem Row024From000Slice0Cell0 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell1 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell2 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell3 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell4 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell5 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell6 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell7 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell8 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell9 : Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice
    (0 : Fin ((10 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row024From000Witnesses[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0 : ∀ j : Fin (indexSliceWidth 10 (0 : Fin ((10 + 15) / 16))),
    Row024From000Claim (indexAfter (n := 34) 24 (indexFromSlice (0 : Fin ((10 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row024From000Slice0Cell0
  · exact Row024From000Slice0Cell1
  · exact Row024From000Slice0Cell2
  · exact Row024From000Slice0Cell3
  · exact Row024From000Slice0Cell4
  · exact Row024From000Slice0Cell5
  · exact Row024From000Slice0Cell6
  · exact Row024From000Slice0Cell7
  · exact Row024From000Slice0Cell8
  · exact Row024From000Slice0Cell9

theorem Row024From000Tail : ∀ j : Fin 10, Row024From000Claim (indexAfter (n := 34) 24 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row024From000Slice0

theorem Row024From000Check : ∀ j : Fin 34, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 34) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v17662 v17782 v19041 v19538 v19041 v19538 v21092 v21109 v23488 v3204\
    0 v32138 v32176 v32138 v32176 v33317 v33355;v05487 v06391 v09563 v09695;v17983 v22172 v21811 v\
    24230 v27457 v28476 v32134 v32640 v22155 v28261 v24218 v28292 v28447 v37210 v32594 v37235;v054\
    45 v06286 v09569 v09722;v17976 v22150 v21802 v24215 v27446 v28441 v32129 v32604 v22146 v28262 \
    v24213 v28293 v28434 v37213 v32588 v37238;v05437 v06244 v09530 v09655;v17981 v22157 v21808 v24\
    216 v27460 v28449 v32135 v32595 v22157 v28259 v24216 v28290 v28449 v37209 v32595 v37234;v1798\
    0 v22177 v21807 v24229 v27450 v28467 v32130 v32625 v22154 v28263 v24214 v28294 v28443 v37214 v\
    32589 v37239;v18981 v22908 v26093 v27007 v27764 v29115 v33313 v33393 v23658 v38255 v32601 v383\
    46 v33318 v40970 v41133 v41224"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v17662/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove204 v17782/EN.Certificate.ReplayGluingRows.Block089.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v19041/EN.Certificate.ReplayGluingRo\
      ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v19538/EN.Certificate.\
      ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v19041/E\
      N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
      ve270 v19538/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0002.maskMove284 v21092/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0002.maskMove303 v21109/EN.Certificate.ReplayGluingRows.Block089.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v23488/EN.Certificate.ReplayGluingRows.B\
      lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v32040/EN.Certificate.Repl\
      ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v32138/EN.Ce\
      rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
      1 v32176/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      003.maskMove395 v32138/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0003.maskMove412 v32176/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0003.maskMove427 v33317/EN.Certificate.ReplayGluingRows.Block\
      089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v33355/EN.Certificate.ReplayGl\
      uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460;v05487/EN.Certif\
      icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v06\
      391/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove113 v09563/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove175 v09695/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove188;v17983/EN.Certificate.ReplayGluingRows.Block089.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v22172/EN.Certificate.ReplayGluingR\
      ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21811/EN.Certificate\
      .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v24230/\
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
      ove256 v27457/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0002.maskMove272 v28476/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0002.maskMove285 v32134/EN.Certificate.ReplayGluingRows.Block089.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v32640/EN.Certificate.ReplayGluingRows.\
      Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v22155/EN.Certificate.Rep\
      layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28261/EN.C\
      ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
      66 v24218/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0003.maskMove384 v28292/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0003.maskMove397 v28447/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37210/EN.Certificate.ReplayGluingRows.Bloc\
      k089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v32594/EN.Certificate.ReplayG\
      luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v37235/EN.Certi\
      ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v\
      05445/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove54 v06286/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove113 v09569/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove174 v09722/EN.Certificate.ReplayGluingRows.Block089.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v17976/EN.Certificate.ReplayGluing\
      Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v22150/EN.Certificat\
      e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21802\
      /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move244 v24215/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove256 v27446/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove272 v28441/EN.Certificate.ReplayGluingRows.Block089.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v32129/EN.Certificate.ReplayGluingRows\
      .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v32604/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v22146/EN.\
      Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      343 v28262/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove366 v24213/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove384 v28293/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v28434/EN.Certificate.ReplayGluingRows.Blo\
      ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37213/EN.Certificate.Replay\
      GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v32588/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 \
      v37238/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove463;v05437/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0000.maskMove55 v06244/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove113 v09530/EN.Certificate.ReplayGluingRows.Block089\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v09655/EN.Certificate.ReplayGluin\
      gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v17981/EN.Certifica\
      te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v2215\
      7/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove228 v21808/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove244 v24216/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0002.maskMove257 v27460/EN.Certificate.ReplayGluingRows.Block089.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v28449/EN.Certificate.ReplayGluingRow\
      s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v32135/EN.Certificate.R\
      eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v32595/EN\
      .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
      e324 v22157/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0002.maskMove343 v28259/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0002.maskMove366 v24216/EN.Certificate.ReplayGluingRows.Block089.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v28290/EN.Certificate.ReplayGluingRows.Bl\
      ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v28449/EN.Certificate.Repla\
      yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37209/EN.Cer\
      tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
      0 v32595/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      003.maskMove447 v37234/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0003.maskMove463;v17980/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove208 v22177/EN.Certificate.ReplayGluingRows.Block\
      089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v21807/EN.Certificate.ReplayGl\
      uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v24229/EN.Certif\
      icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v2\
      7450/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove272 v28467/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove285 v32130/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove305 v32625/EN.Certificate.ReplayGluingRows.Block089.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v22154/EN.Certificate.ReplayGluing\
      Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28263/EN.Certificat\
      e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v24214\
      /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
      Move384 v28294/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0003.maskMove397 v28443/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove414 v37214/EN.Certificate.ReplayGluingRows.Block089.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v32589/EN.Certificate.ReplayGluingRows\
      .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v37239/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v18981/EN.\
      Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      213 v22908/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove233 v26093/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove246 v27007/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v27764/EN.Certificate.ReplayGluingRows.Blo\
      ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v29115/EN.Certificate.Replay\
      GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v33313/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 \
      v33393/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove327 v23658/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove349 v38255/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove371 v32601/EN.Certificate.ReplayGluingRows.Block08\
      9.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38346/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33318/EN.Certific\
      ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v409\
      70/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove433 v41133/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0003.maskMove450 v41224/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove467"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1 = true

theorem Row025From000Slice0Cell0 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell1 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell2 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell3 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell4 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell5 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell6 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell7 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell8 : Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice
    (0 : Fin ((9 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row025From000Witnesses[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0 : ∀ j : Fin (indexSliceWidth 9 (0 : Fin ((9 + 15) / 16))),
    Row025From000Claim (indexAfter (n := 34) 25 (indexFromSlice (0 : Fin ((9 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row025From000Slice0Cell0
  · exact Row025From000Slice0Cell1
  · exact Row025From000Slice0Cell2
  · exact Row025From000Slice0Cell3
  · exact Row025From000Slice0Cell4
  · exact Row025From000Slice0Cell5
  · exact Row025From000Slice0Cell6
  · exact Row025From000Slice0Cell7
  · exact Row025From000Slice0Cell8

theorem Row025From000Tail : ∀ j : Fin 9, Row025From000Claim (indexAfter (n := 34) 25 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row025From000Slice0

theorem Row025From000Check : ∀ j : Fin 34, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 34) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block089.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows024From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01432 v02262;v07081 v09790 v08655 v09964;v01390 v02183;v07028 v0977\
    2 v08569 v09971;v01353 v02130;v07061 v09782 v08642 v09957;v07088 v09779 v08595 v09978;v07574 v\
    10361 v12764 v13553"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v01432/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove0 v02262/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove33;v07081/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09790/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v08655/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09964/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v01390/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02183/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v07028/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v0977\
    2/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    1 v08569/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove121 v09971/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove152;v01353/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove1 v02130/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove34;v07061/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove62 v09782/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v08642/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v09957/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v07088/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09779/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v08595/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09978/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v07\
    574/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e63 v10361/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove94 v12764/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove123 v13553/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove154"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1 = true

theorem Row026From000Slice0Cell0 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell1 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell2 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell3 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell4 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell5 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell6 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell7 : Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice
    (0 : Fin ((8 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template53
      (Row026From000Witnesses[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0 : ∀ j : Fin (indexSliceWidth 8 (0 : Fin ((8 + 15) / 16))),
    Row026From000Claim (indexAfter (n := 34) 26 (indexFromSlice (0 : Fin ((8 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row026From000Slice0Cell0
  · exact Row026From000Slice0Cell1
  · exact Row026From000Slice0Cell2
  · exact Row026From000Slice0Cell3
  · exact Row026From000Slice0Cell4
  · exact Row026From000Slice0Cell5
  · exact Row026From000Slice0Cell6
  · exact Row026From000Slice0Cell7

theorem Row026From000Tail : ∀ j : Fin 8, Row026From000Claim (indexAfter (n := 34) 26 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row026From000Slice0

theorem Row026From000Check : ∀ j : Fin 34, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 34) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v17666 v23494 v19046 v32144 v19046 v32144 v21099 v33324 v17785 v320\
    46 v19543 v32184 v19543 v32184 v21123 v33362;v07028 v09776 v08569 v10020;v17656 v23484 v19024 \
    v32132 v19021 v32131 v21093 v33327 v17771 v32048 v19513 v32198 v19510 v32187 v21124 v33365;v07\
    061 v09756 v08642 v09887;v17664 v23490 v19042 v32139 v19045 v32143 v21094 v33318 v17783 v3204\
    1 v19539 v32177 v19542 v32183 v21111 v33356;v17660 v23495 v19037 v32150 v19028 v32145 v21098 v\
    33326 v17776 v32047 v19528 v32197 v19518 v32185 v21126 v33364;v18979 v23649 v27767 v33307 v260\
    87 v32615 v33332 v41139 v22905 v38244 v29132 v40985 v27003 v38314 v33436 v41251"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v17666/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove209 v23494/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove229 v19046/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v32144/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19046/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v32144/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v21099/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v33324/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v17\
    785/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e344 v32046/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove367 v19543/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove385 v32184/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove398 v19543/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove415 v32184/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove432 v21123/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v33362/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v07028/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v09776/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v08569/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176 v10020/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v1\
    7656/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve209 v23484/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove229 v19024/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove245 v32132/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove258 v19021/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove273 v32131/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v21093/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v33327/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v17771/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v32048/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v19513/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v32198/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 \
    v19510/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move415 v32187/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove432 v21124/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove448 v33365/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove465;v07061/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove57 v09756/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v08642/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177 v09887/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v17664/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v23490/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v19042/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v32139/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    9 v19045/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove273 v32143/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove286 v21094/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove309 v33318/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove326 v17783/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove345 v32041/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v19539/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v32177/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v19542/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v32183/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v21111/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v333\
    56/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    466;v17660/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove211 v23495/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove231 v19037/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove245 v32150/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove259 v19028/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove273 v32145/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v21098/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v33326/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v17776/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v32047/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v19528/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v3\
    2197/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve398 v19518/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove415 v32185/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove432 v21126/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove448 v33364/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove465;v18979/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v23649/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v27767/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v33307/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v26087/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32615/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v33332/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 \
    v41139/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move328 v22905/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove351 v38244/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove373 v29132/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove387 v40985/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove401 v27003/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v38314/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v33436/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v41251/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1 = true

theorem Row027From000Slice0Cell0 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell1 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template55
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell2 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell3 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template55
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell4 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell5 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell6 : Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice
    (0 : Fin ((7 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template56
      (Row027From000Witnesses[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0 : ∀ j : Fin (indexSliceWidth 7 (0 : Fin ((7 + 15) / 16))),
    Row027From000Claim (indexAfter (n := 34) 27 (indexFromSlice (0 : Fin ((7 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row027From000Slice0Cell0
  · exact Row027From000Slice0Cell1
  · exact Row027From000Slice0Cell2
  · exact Row027From000Slice0Cell3
  · exact Row027From000Slice0Cell4
  · exact Row027From000Slice0Cell5
  · exact Row027From000Slice0Cell6

theorem Row027From000Tail : ∀ j : Fin 7, Row027From000Claim (indexAfter (n := 34) 27 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row027From000Slice0

theorem Row027From000Check : ∀ j : Fin 34, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 34) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block089.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows024From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01374 v02151;v07014 v09760 v08543 v10034;v01311 v02067;v07021 v09\
    766 v08562 v09999;v07034 v09787 v08549 v10041;v07579 v10321 v12803 v13539"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v01374/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove0 v02151/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove33;v07014/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09760/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v08543/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v10034/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v01311/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02067/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v07021/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v09\
    766/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e92 v08562/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove122 v09999/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove152;v07034/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove61 v09787/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove91 v08549/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove121 v10041/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v07579/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10321/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v12803/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v13539/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1 = true

theorem Row028From000Slice0Cell0 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell1 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell2 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell3 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell4 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell5 : Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice
    (0 : Fin ((6 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template53
      (Row028From000Witnesses[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0 : ∀ j : Fin (indexSliceWidth 6 (0 : Fin ((6 + 15) / 16))),
    Row028From000Claim (indexAfter (n := 34) 28 (indexFromSlice (0 : Fin ((6 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row028From000Slice0Cell0
  · exact Row028From000Slice0Cell1
  · exact Row028From000Slice0Cell2
  · exact Row028From000Slice0Cell3
  · exact Row028From000Slice0Cell4
  · exact Row028From000Slice0Cell5

theorem Row028From000Tail : ∀ j : Fin 6, Row028From000Claim (indexAfter (n := 34) 28 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row028From000Slice0

theorem Row028From000Check : ∀ j : Fin 34, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 34) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17653 v23482 v19017 v32128 v19017 v32128 v21090 v33333 v17767 v3\
    2054 v19505 v32207 v19505 v32207 v21127 v33371;v07021 v09749 v08562 v09894;v17655 v23483 v1902\
    0 v32129 v19023 v32130 v21092 v33321 v17770 v32043 v19509 v32180 v19512 v32193 v21112 v33359;v\
    17654 v23485 v19019 v32136 v19018 v32133 v21091 v33331 v17768 v32052 v19507 v32205 v19506 v322\
    02 v21128 v33369;v18966 v23650 v27762 v33308 v26066 v32590 v33322 v41127 v22889 v38240 v29090 \
    v40982 v26991 v38310 v33424 v41252"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17653/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove209 v23482/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove229 v19017/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v32128/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v19017/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v32128/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v21090/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v33333/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v\
    17767/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove344 v32054/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove367 v19505/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove385 v32207/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove398 v19505/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove415 v32207/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v21127/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v33371/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v07021/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09749/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v08562/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177 v09894/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;\
    v17655/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move210 v23483/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove230 v19020/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove245 v32129/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove258 v19023/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove273 v32130/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v21092/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v33321/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v17770/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v32043/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v19509/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v32180\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    8 v19512/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove415 v32193/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove432 v21112/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove449 v33359/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove466;v17654/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove211 v23485/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v19019/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v32136/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v19018/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v32133/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v21091/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v333\
    31/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    326 v17768/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove346 v32052/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove369 v19507/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove385 v32205/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove398 v19506/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove415 v32202/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v21128/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v33369/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466;v18966/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v23650/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v27762/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v3\
    3308/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve262 v26066/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove276 v32590/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove289 v33322/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove311 v41127/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove328 v22889/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v38240/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v29090/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v40982/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v26991/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v38310/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v33424/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 \
    v41252/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move468"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1 = true

theorem Row029From000Slice0Cell0 : Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row029From000Witnesses[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell1 : Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template55
      (Row029From000Witnesses[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell2 : Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row029From000Witnesses[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell3 : Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row029From000Witnesses[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell4 : Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice
    (0 : Fin ((5 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template56
      (Row029From000Witnesses[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0 : ∀ j : Fin (indexSliceWidth 5 (0 : Fin ((5 + 15) / 16))),
    Row029From000Claim (indexAfter (n := 34) 29 (indexFromSlice (0 : Fin ((5 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row029From000Slice0Cell0
  · exact Row029From000Slice0Cell1
  · exact Row029From000Slice0Cell2
  · exact Row029From000Slice0Cell3
  · exact Row029From000Slice0Cell4

theorem Row029From000Tail : ∀ j : Fin 5, Row029From000Claim (indexAfter (n := 34) 29 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row029From000Slice0

theorem Row029From000Check : ∀ j : Fin 34, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 34) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block089.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows024From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01295 v02051;v07047 v09748 v08635 v09880;v07068 v09755 v08588 v\
    09901;v07585 v10289 v12767 v13485"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v01295/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove0 v02051/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove33;v07047/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09748/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v08635/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09880/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v07068/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09755/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v08588/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    1 v09901/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove152;v07585/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove63 v10289/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove95 v12767/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove124 v13485/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove153"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1 = true

theorem Row030From000Slice0Cell0 : Row030From000Claim (indexAfter (n := 34) 30 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template51
      (Row030From000Witnesses[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell1 : Row030From000Claim (indexAfter (n := 34) 30 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row030From000Witnesses[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell2 : Row030From000Claim (indexAfter (n := 34) 30 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template52
      (Row030From000Witnesses[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell3 : Row030From000Claim (indexAfter (n := 34) 30 (indexFromSlice
    (0 : Fin ((4 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template53
      (Row030From000Witnesses[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0 : ∀ j : Fin (indexSliceWidth 4 (0 : Fin ((4 + 15) / 16))),
    Row030From000Claim (indexAfter (n := 34) 30 (indexFromSlice (0 : Fin ((4 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row030From000Slice0Cell0
  · exact Row030From000Slice0Cell1
  · exact Row030From000Slice0Cell2
  · exact Row030From000Slice0Cell3

theorem Row030From000Tail : ∀ j : Fin 4, Row030From000Claim (indexAfter (n := 34) 30 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row030From000Slice0

theorem Row030From000Check : ∀ j : Fin 34, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 34) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17662 v23488 v19041 v32138 v19041 v32138 v21092 v33317 v17782 \
    v32040 v19538 v32176 v19538 v32176 v21109 v33355;v17659 v23491 v19036 v32147 v19027 v32140 v21\
    094 v33320 v17775 v32042 v19527 v32192 v19517 v32178 v21114 v33358;v18983 v23651 v27776 v3331\
    0 v26097 v32599 v33334 v41128 v22911 v38243 v29135 v40984 v27008 v38313 v33438 v41250"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17662/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove209 v23488/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v19041/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v32138/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v19041/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v32138/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v21092/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v33317/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    5 v17782/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove344 v32040/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove367 v19538/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove385 v32176/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove398 v19538/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove415 v32176/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v21109/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v33355/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v17659/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v23491/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v19036/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v321\
    47/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    258 v19027/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove273 v32140/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove286 v21094/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove308 v33320/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove325 v17775/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove346 v32042/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v19527/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v32192/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v19517/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v32178/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v21114/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v3\
    3358/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve465;v18983/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove214 v23651/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove234 v27776/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove247 v33310/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove262 v26097/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32599/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v33334/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v41128/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v22911/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v38243/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v29135/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 \
    v40984/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move401 v27008/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove418 v38313/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove434 v33438/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove451 v41250/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove468"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1 = true

theorem Row031From000Slice0Cell0 : Row031From000Claim (indexAfter (n := 34) 31 (indexFromSlice
    (0 : Fin ((3 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row031From000Witnesses[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell1 : Row031From000Claim (indexAfter (n := 34) 31 (indexFromSlice
    (0 : Fin ((3 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row031From000Witnesses[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell2 : Row031From000Claim (indexAfter (n := 34) 31 (indexFromSlice
    (0 : Fin ((3 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template56
      (Row031From000Witnesses[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0 : ∀ j : Fin (indexSliceWidth 3 (0 : Fin ((3 + 15) / 16))),
    Row031From000Claim (indexAfter (n := 34) 31 (indexFromSlice (0 : Fin ((3 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row031From000Slice0Cell0
  · exact Row031From000Slice0Cell1
  · exact Row031From000Slice0Cell2

theorem Row031From000Tail : ∀ j : Fin 3, Row031From000Claim (indexAfter (n := 34) 31 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row031From000Slice0

theorem Row031From000Check : ∀ j : Fin 34, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 34) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block089.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows032From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17658 v23498 v19026 v32152 v19026 v32152 v21096 v33330 v1777\
    3 v32051 v19515 v32201 v19515 v32201 v21130 v33368;v18975 v23653 v27769 v33311 v26081 v32620 v\
    33328 v41140 v22900 v38241 v29107 v40983 v26997 v38311 v33429 v41253"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v17658/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove209 v23498/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v19026/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v32152/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v19026/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v32152/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v21096/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v33330\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    5 v17773/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove344 v32051/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove367 v19515/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove385 v32201/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove398 v19515/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove415 v32201/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v21130/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v33368/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v18975/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v23653/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v27769/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v333\
    11/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    262 v26081/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove276 v32620/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove289 v33328/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove311 v41140/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove328 v22900/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove351 v38241/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v29107/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v40983/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v26997/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v38311/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v33429/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v4\
    1253/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve468"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1 = true

theorem Row032From000Slice0Cell0 : Row032From000Claim (indexAfter (n := 34) 32 (indexFromSlice
    (0 : Fin ((2 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template54
      (Row032From000Witnesses[(indexAfter (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell1 : Row032From000Claim (indexAfter (n := 34) 32 (indexFromSlice
    (0 : Fin ((2 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template56
      (Row032From000Witnesses[(indexAfter (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0 : ∀ j : Fin (indexSliceWidth 2 (0 : Fin ((2 + 15) / 16))),
    Row032From000Claim (indexAfter (n := 34) 32 (indexFromSlice (0 : Fin ((2 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row032From000Slice0Cell0
  · exact Row032From000Slice0Cell1

theorem Row032From000Tail : ∀ j : Fin 2, Row032From000Claim (indexAfter (n := 34) 32 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row032From000Slice0

theorem Row032From000Check : ∀ j : Fin 34, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 34) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19941 v23777 v27936 v33375 v27936 v33375 v41136 v41915 v2378\
    5 v44806 v33396 v45131 v33396 v45131 v41920 v46381"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19941/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove215 v23777/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v27936/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v33375/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v27936/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v33375/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v41136/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v4191\
    5/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    30 v23785/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove352 v44806/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove374 v33396/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove388 v45131/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove402 v33396/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove419 v45131/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435 v41920/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v46381/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1 = true

theorem Row033From000Slice0Cell0 : Row033From000Claim (indexAfter (n := 34) 33 (indexFromSlice
    (0 : Fin ((1 + 15) / 16)) ⟨0, by decide⟩)) := by
  decide +kernel

theorem Row033From000Slice0 : ∀ j : Fin (indexSliceWidth 1 (0 : Fin ((1 + 15) / 16))),
    Row033From000Claim (indexAfter (n := 34) 33 (indexFromSlice (0 : Fin ((1 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row033From000Slice0Cell0

theorem Row033From000Tail : ∀ j : Fin 1, Row033From000Claim (indexAfter (n := 34) 33 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row033From000Slice0

theorem Row033From000Check : ∀ j : Fin 34, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 34) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block089.Rows032From000
end
end
end

/- ENReplay.Batches.GluingBlock089.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows000From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01430 v02260;v01388 v02181;v01351 v02128;v02526 v02738;v02539 v02751;v02539 v02675;v02696 v03\
    000;v02751 v03076;v02607 v02903;v02751 v02979;v02699 v03003;v06214 v08663 v12521 v12614;v0626\
    3 v08719 v12528 v12621;v02757 v03077;v06277 v08754 v12538 v12639;v02610 v02906;v06270 v08726 v\
    12535 v12628;v02754 v02980;v06291 v08740 v12538 v12632;v02530 v02741;v05471 v06375 v09567 v096\
    99;v02542 v02754;v05435 v06291 v09548 v09678;v05459 v06326 v09553 v09685;v02540 v02681;v05485 \
    v06389 v09560 v09692;v01431 v02261;v07078 v09785 v08650 v09960;v01389 v02182;v07024 v09770 v08\
    563 v09967;v01352 v02129;v07057 v09781 v08636 v09953;v07084 v09774 v08589 v09974;v07570 v1035\
    9 v12759 v13552"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01430/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove0 v02260/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove33;v01388/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove0 v02181/EN.Certificate.ReplayGluingRows.Block089.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v01351/EN.Certificate.ReplayGluingRows.\
      Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02128/EN.Certificate.Repla\
      yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02526/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v\
      02738/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove40;v02539/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove14 v02751/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove40;v02539/EN.Certificate.ReplayGluingRows.Block089.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02675/EN.Certificate.ReplayGluingRow\
      s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v02696/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03000/EN.C\
      ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
      1;v02751/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove21 v03076/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove41;v02607/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove21 v02903/EN.Certificate.ReplayGluingRows.Block089\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v02751/EN.Certificate.ReplayGluing\
      Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02979/EN.Certificate\
      .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v02699/E\
      N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve22 v03003/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove41;v06214/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove58 v08663/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove89 v12521/EN.Certificate.ReplayGluingRows.Block\
      089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v12614/EN.Certificate.ReplayGl\
      uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v06263/EN.Certif\
      icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v08\
      719/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove89 v12528/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove115 v12621/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove148;v02757/EN.Certificate.ReplayGluingRows.Block089.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v03077/EN.Certificate.ReplayGluingRow\
      s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v06277/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v08754/EN.C\
      ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
      9 v12538/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove115 v12639/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove148;v02610/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove22 v02906/EN.Certificate.ReplayGluingRows.Block0\
      89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v06270/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v08726/EN.Certifica\
      te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v12535\
      /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move117 v12628/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove149;v02754/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove22 v02980/EN.Certificate.ReplayGluingRows.Block089.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v06291/EN.Certificate.ReplayGluingRows.B\
      lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v08740/EN.Certificate.Repla\
      yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v12538/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 \
      v12632/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove148;v02530/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0000.maskMove14 v02741/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove40;v05471/EN.Certificate.ReplayGluingRows.Block089.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06375/EN.Certificate.ReplayGluingR\
      ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v09567/EN.Certificate.\
      ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v09699/E\
      N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve150;v02542/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove16 v02754/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove40;v05435/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06291/EN.Certificate.ReplayGluingRows.Bloc\
      k089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v09548/EN.Certificate.ReplayGl\
      uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09678/EN.Certif\
      icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v0\
      5459/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove59 v06326/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove90 v09553/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove120 v09685/EN.Certificate.ReplayGluingRows.Block089.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v02540/EN.Certificate.ReplayGluingRo\
      ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02681/EN.Certificate.R\
      eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v05485/EN.\
      Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      59 v06389/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove90 v09560/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove120 v09692/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove150;v01431/EN.Certificate.ReplayGluingRows.Block\
      089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02261/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v07078/EN.Certifica\
      te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09785\
      /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move93 v08650/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove121 v09960/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0001.maskMove152;v01389/EN.Certificate.ReplayGluingRows.Block089.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02182/EN.Certificate.ReplayGluingRows.Bl\
      ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v07024/EN.Certificate.Replay\
      GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09770/EN.Certi\
      ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v0\
      8563/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove121 v09967/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0001.maskMove152;v01352/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove1 v02129/EN.Certificate.ReplayGluingRows.Block089.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v07057/EN.Certificate.ReplayGluingRow\
      s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v09781/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v08636/EN.C\
      ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
      22 v09953/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove152;v07084/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove61 v09774/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove93 v08589/EN.Certificate.ReplayGluingRows.Block0\
      89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09974/EN.Certificate.ReplayGlu\
      ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v07570/EN.Certifi\
      cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v103\
      59/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove94 v12759/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove123 v13552/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove154"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1 = true

theorem Row000From000Slice0Cell0 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨0, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell1 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨1, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell2 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨2, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell3 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨3, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell4 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨4, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell5 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨5, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell6 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨6, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell7 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨7, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell8 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨8, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell9 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨9, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell10 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨10, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell11 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨11, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell12 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨12, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell13 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨13, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell14 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨14, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell15 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨15, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0 : ∀ j : Fin (indexSliceWidth 34 (0 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16)) j) := by
  intro j
  fin_cases j
  · exact Row000From000Slice0Cell0
  · exact Row000From000Slice0Cell1
  · exact Row000From000Slice0Cell2
  · exact Row000From000Slice0Cell3
  · exact Row000From000Slice0Cell4
  · exact Row000From000Slice0Cell5
  · exact Row000From000Slice0Cell6
  · exact Row000From000Slice0Cell7
  · exact Row000From000Slice0Cell8
  · exact Row000From000Slice0Cell9
  · exact Row000From000Slice0Cell10
  · exact Row000From000Slice0Cell11
  · exact Row000From000Slice0Cell12
  · exact Row000From000Slice0Cell13
  · exact Row000From000Slice0Cell14
  · exact Row000From000Slice0Cell15

theorem Row000From000Slice1Cell0 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨0, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell1 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨1, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell2 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨2, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell3 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨3, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell4 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨4, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell5 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨5, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell6 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨6, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell7 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨7, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell8 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨8, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell9 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨9, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell10 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨10, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell11 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨11, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell12 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨12, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell13 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨13, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell14 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨14, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell15 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨15, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1 : ∀ j : Fin (indexSliceWidth 34 (1 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16)) j) := by
  intro j
  fin_cases j
  · exact Row000From000Slice1Cell0
  · exact Row000From000Slice1Cell1
  · exact Row000From000Slice1Cell2
  · exact Row000From000Slice1Cell3
  · exact Row000From000Slice1Cell4
  · exact Row000From000Slice1Cell5
  · exact Row000From000Slice1Cell6
  · exact Row000From000Slice1Cell7
  · exact Row000From000Slice1Cell8
  · exact Row000From000Slice1Cell9
  · exact Row000From000Slice1Cell10
  · exact Row000From000Slice1Cell11
  · exact Row000From000Slice1Cell12
  · exact Row000From000Slice1Cell13
  · exact Row000From000Slice1Cell14
  · exact Row000From000Slice1Cell15

theorem Row000From000Slice2Cell0 : Row000From000Claim (indexFromSlice (2 : Fin ((34 + 15) / 16))
    ⟨0, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row000From000Witnesses[(indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice2Cell1 : Row000From000Claim (indexFromSlice (2 : Fin ((34 + 15) / 16))
    ⟨1, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template9
      (Row000From000Witnesses[(indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice2 : ∀ j : Fin (indexSliceWidth 34 (2 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (2 : Fin ((34 + 15) / 16)) j) := by
  intro j
  fin_cases j
  · exact Row000From000Slice2Cell0
  · exact Row000From000Slice2Cell1

theorem Row000From000Tail : ∀ j : Fin 34, Row000From000Claim j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row000From000Slice0
  · exact Row000From000Slice1
  · exact Row000From000Slice2

theorem Row000From000Check : ∀ j : Fin 34, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 34) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v01372 v02149;v01309 v02065;v02539 v02751;v02513 v02772;v02526 v02696;v02675 v02979;v02717 v0\
    3055;v02586 v02882;v02738 v03000;v02678 v02982;v06235 v08705 v12559 v12689;v06312 v08796 v1257\
    8 v12742;v02723 v03058;v06361 v08901 v12566 v12735;v02592 v02885;v06340 v08831 v12528 v12621;v\
    02741 v03001;v06375 v08880 v12573 v12717;v02546 v02757;v05428 v06277 v09560 v09725;v02516 v027\
    75;v05409 v06256 v09534 v09706;v05421 v06263 v09541 v09713;v02527 v02702;v05442 v06284 v09567 \
    v09720;v01389 v02182;v07024 v09774 v08563 v10016;v01373 v02150;v07011 v09758 v08538 v10030;v01\
    310 v02066;v07017 v09765 v08556 v09995;v07031 v09785 v08544 v10037;v07577 v10319 v12802 v13538"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01372/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
    kMove0 v02149/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove33;v01309/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove1 v02065/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove34;v02539/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove13 v02751/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove39;v02513/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02772/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02526/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02696/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v02675/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02979/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v02717/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v030\
    55/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    41;v02586/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove21 v02882/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove41;v02738/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove21 v03000/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove42;v02678/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove22 v02982/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v06235/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v08705/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v12559/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12689/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v06312/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v08796/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v1257\
    8/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    17 v12742/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove149;v02723/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove21 v03058/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove41;v06361/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove58 v08901/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove89 v12566/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12735/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v02592/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v02885/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v06340/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v08831/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v12528/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12\
    621/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e149;v02741/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove22 v03001/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove42;v06375/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove58 v08880/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove89 v12573/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove117 v12717/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v02546/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02757/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v05428/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06277/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v09560/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09725/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v\
    02516/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove16 v02775/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove40;v05409/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove59 v06256/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove90 v09534/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove119 v09706/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove150;v05421/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06263/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v09541/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09713/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v02527/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02702/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v05442/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 \
    v06284/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move90 v09567/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove119 v09720/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove151;v01389/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove1 v02182/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove34;v07024/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove62 v09774/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v08563/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v10016/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v01373/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02150/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v07011/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09758/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v\
    08538/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove121 v10030/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove152;v01310/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove1 v02066/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove34;v07017/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove62 v09765/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove91 v08556/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v09995/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v07031/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09785/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v08544/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v10037/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v07577\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    3 v10319/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove94 v12802/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove123 v13538/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove154"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1 = true

theorem Row001From000Slice0Cell0 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell1 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell2 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell3 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell4 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell5 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell6 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell7 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell8 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell9 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell10 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell11 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell12 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell13 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell14 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell15 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0 : ∀ j : Fin (indexSliceWidth 33 (0 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row001From000Slice0Cell0
  · exact Row001From000Slice0Cell1
  · exact Row001From000Slice0Cell2
  · exact Row001From000Slice0Cell3
  · exact Row001From000Slice0Cell4
  · exact Row001From000Slice0Cell5
  · exact Row001From000Slice0Cell6
  · exact Row001From000Slice0Cell7
  · exact Row001From000Slice0Cell8
  · exact Row001From000Slice0Cell9
  · exact Row001From000Slice0Cell10
  · exact Row001From000Slice0Cell11
  · exact Row001From000Slice0Cell12
  · exact Row001From000Slice0Cell13
  · exact Row001From000Slice0Cell14
  · exact Row001From000Slice0Cell15

theorem Row001From000Slice1Cell0 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell1 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell2 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell3 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell4 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell5 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell6 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell7 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell8 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell9 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell10 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell11 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell12 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell13 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell14 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell15 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1 : ∀ j : Fin (indexSliceWidth 33 (1 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row001From000Slice1Cell0
  · exact Row001From000Slice1Cell1
  · exact Row001From000Slice1Cell2
  · exact Row001From000Slice1Cell3
  · exact Row001From000Slice1Cell4
  · exact Row001From000Slice1Cell5
  · exact Row001From000Slice1Cell6
  · exact Row001From000Slice1Cell7
  · exact Row001From000Slice1Cell8
  · exact Row001From000Slice1Cell9
  · exact Row001From000Slice1Cell10
  · exact Row001From000Slice1Cell11
  · exact Row001From000Slice1Cell12
  · exact Row001From000Slice1Cell13
  · exact Row001From000Slice1Cell14
  · exact Row001From000Slice1Cell15

theorem Row001From000Slice2Cell0 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (2
    : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (2 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template9
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (2 : Fin ((33 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (2 : Fin ((33 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice2 : ∀ j : Fin (indexSliceWidth 33 (2 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (2 : Fin ((33 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row001From000Slice2Cell0

theorem Row001From000Tail : ∀ j : Fin 33, Row001From000Claim (indexAfter (n := 34) 1 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row001From000Slice0
  · exact Row001From000Slice1
  · exact Row001From000Slice2

theorem Row001From000Check : ∀ j : Fin 34, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 34) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block089.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows000From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01293 v02049;v02539 v02675;v02526 v02696;v02539 v02662;v02662 v02958;v02641 v03034;v02565 v\
    02861;v02675 v02958;v02665 v02961;v06242 v08698 v12556 v12685;v06319 v08789 v12559 v12689;v026\
    47 v03037;v06368 v08894 v12549 v12703;v02571 v02864;v06347 v08824 v12521 v12614;v02681 v02959;\
    v06389 v08873 v12559 v12696;v02546 v02678;v05428 v06235 v09527 v09659;v02535 v02699;v05416 v06\
    214 v09513 v09638;v05421 v06221 v09520 v09645;v02542 v02665;v05435 v06242 v09527 v09652;v0135\
    2 v02129;v07057 v09754 v08636 v09883;v01310 v02066;v07017 v09747 v08556 v09890;v01294 v02050;v\
    07044 v09747 v08630 v09876;v07064 v09754 v08582 v09897;v07581 v10288 v12766 v13484"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01293/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
      00.maskMove0 v02049/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove33;v02539/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove17 v02675/EN.Certificate.ReplayGluingRows.Block089.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02526/EN.Certificate.ReplayGluingRo\
      ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02696/EN.Certificate.R\
      eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02539/EN.\
      Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      20 v02662/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove40;v02662/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove21 v02958/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove41;v02641/EN.Certificate.ReplayGluingRows.Block08\
      9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v03034/EN.Certificate.ReplayGluin\
      gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v02565/EN.Certificat\
      e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v02861/\
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove41;v02675/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove21 v02958/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove42;v02665/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02961/EN.Certificate.ReplayGluingRows.Bloc\
      k089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v06242/EN.Certificate.ReplayGl\
      uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v08698/EN.Certifi\
      cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v125\
      56/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove117 v12685/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove149;v06319/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove58 v08789/EN.Certificate.ReplayGluingRows.Block089.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v12559/EN.Certificate.ReplayGluingRows\
      .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v12689/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v02647/EN.\
      Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      21 v03037/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove41;v06368/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove58 v08894/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove89 v12549/EN.Certificate.ReplayGluingRows.Block08\
      9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12703/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v02571/EN.Certific\
      ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v0286\
      4/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove41;v06347/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove58 v08824/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove89 v12521/EN.Certificate.ReplayGluingRows.Block089.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12614/EN.Certificate.ReplayGluingRows.B\
      lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v02681/EN.Certificate.Repl\
      ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v02959/EN.Cer\
      tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;\
      v06389/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove58 v08873/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove89 v12559/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove117 v12696/EN.Certificate.ReplayGluingRows.Block089.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v02546/EN.Certificate.ReplayGluing\
      Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v02678/EN.Certificate\
      .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v05428/E\
      N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve60 v06235/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove90 v09527/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove119 v09659/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v02535/EN.Certificate.ReplayGluingRows.Blo\
      ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02699/EN.Certificate.ReplayG\
      luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v05416/EN.Certif\
      icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06\
      214/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove90 v09513/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove119 v09638/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove150;v05421/EN.Certificate.ReplayGluingRows.Block089.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v06221/EN.Certificate.ReplayGluingRow\
      s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v09520/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09645/EN.\
      Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      150;v02542/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove20 v02665/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove40;v05435/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove60 v06242/EN.Certificate.ReplayGluingRows.Block0\
      89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v09527/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v09652/EN.Certific\
      ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v013\
      52/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove0 v02129/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove33;v07057/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove61 v09754/EN.Certificate.ReplayGluingRows.Block089.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v08636/EN.Certificate.ReplayGluingRows.Bl\
      ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09883/EN.Certificate.Repla\
      yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v01310/EN.Cer\
      tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v\
      02066/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove33;v07017/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove61 v09747/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove91 v08556/EN.Certificate.ReplayGluingRows.Block089.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09890/EN.Certificate.ReplayGluingRo\
      ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v01294/EN.Certificate.\
      ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02050/EN.\
      Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      33;v07044/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove61 v09747/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove92 v08630/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove121 v09876/EN.Certificate.ReplayGluingRows.Block0\
      89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v07064/EN.Certificate.ReplayGlu\
      ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09754/EN.Certific\
      ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v0858\
      2/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove121 v09897/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove152;v07581/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove63 v10288/EN.Certificate.ReplayGluingRows.Block089.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v12766/EN.Certificate.ReplayGluingRows.\
      Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v13484/EN.Certificate.Rep\
      layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1 = true

theorem Row002From000Slice0Cell0 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell1 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell2 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell3 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell4 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell5 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell6 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell7 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell8 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell9 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell10 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell11 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell12 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell13 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell14 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell15 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0 : ∀ j : Fin (indexSliceWidth 32 (0 : Fin ((32 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row002From000Slice0Cell0
  · exact Row002From000Slice0Cell1
  · exact Row002From000Slice0Cell2
  · exact Row002From000Slice0Cell3
  · exact Row002From000Slice0Cell4
  · exact Row002From000Slice0Cell5
  · exact Row002From000Slice0Cell6
  · exact Row002From000Slice0Cell7
  · exact Row002From000Slice0Cell8
  · exact Row002From000Slice0Cell9
  · exact Row002From000Slice0Cell10
  · exact Row002From000Slice0Cell11
  · exact Row002From000Slice0Cell12
  · exact Row002From000Slice0Cell13
  · exact Row002From000Slice0Cell14
  · exact Row002From000Slice0Cell15

theorem Row002From000Slice1Cell0 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell1 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell2 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell3 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell4 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell5 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell6 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell7 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell8 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell9 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell10 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell11 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell12 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell13 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell14 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell15 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template9
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1 : ∀ j : Fin (indexSliceWidth 32 (1 : Fin ((32 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row002From000Slice1Cell0
  · exact Row002From000Slice1Cell1
  · exact Row002From000Slice1Cell2
  · exact Row002From000Slice1Cell3
  · exact Row002From000Slice1Cell4
  · exact Row002From000Slice1Cell5
  · exact Row002From000Slice1Cell6
  · exact Row002From000Slice1Cell7
  · exact Row002From000Slice1Cell8
  · exact Row002From000Slice1Cell9
  · exact Row002From000Slice1Cell10
  · exact Row002From000Slice1Cell11
  · exact Row002From000Slice1Cell12
  · exact Row002From000Slice1Cell13
  · exact Row002From000Slice1Cell14
  · exact Row002From000Slice1Cell15

theorem Row002From000Tail : ∀ j : Fin 32, Row002From000Claim (indexAfter (n := 34) 2 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row002From000Slice0
  · exact Row002From000Slice1

theorem Row002From000Check : ∀ j : Fin 34, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 34) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v01430 v02260;v01388 v02181;v01351 v02128;v02696 v03000;v02751 v03076;v02751 v02979;v02607 \
    v02903;v02699 v03003;v06214 v08663 v12521 v12614;v06263 v08719 v12528 v12621;v02757 v03077;v06\
    277 v08754 v12538 v12639;v02754 v02980;v06291 v08740 v12538 v12632;v02610 v02906;v06270 v0872\
    6 v12535 v12628;v01431 v02261;v07078 v08650 v09785 v09960;v01389 v02182;v07024 v08563 v09770 v\
    09967;v07084 v08589 v09774 v09974;v01352 v02129;v07057 v08636 v09781 v09953;v02530 v02741;v054\
    71 v09567 v06375 v09699;v02542 v02754;v05435 v09548 v06291 v09678;v02540 v02681;v05485 v09560 \
    v06389 v09692;v05459 v09553 v06326 v09685;v07601 v12753 v10380 v13611"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01430/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove23 v02260/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove43;v01388/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove23 v02181/EN.Certificate.ReplayGluingRows.Block089\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43;v01351/EN.Certificate.ReplayGluing\
      Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24 v02128/EN.Certificate\
      .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44;v02696/E\
      N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve28 v03000/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove47;v02751/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove27 v03076/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove47;v02751/EN.Certificate.ReplayGluingRows.Block\
      089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28 v02979/EN.Certificate.ReplayGlu\
      ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48;v02607/EN.Certific\
      ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v0290\
      3/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove47;v02699/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove28 v03003/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove47;v06214/EN.Certificate.ReplayGluingRows.Block089.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08663/EN.Certificate.ReplayGluingRows.Bl\
      ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12521/EN.Certificate.Replay\
      GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v12614/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;\
      v06263/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove65 v08719/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove96 v12528/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove125 v12621/EN.Certificate.ReplayGluingRows.Block089.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v02757/EN.Certificate.ReplayGluing\
      Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v03077/EN.Certificate\
      .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48;v06277/E\
      N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve65 v08754/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove96 v12538/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove125 v12639/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v02754/EN.Certificate.ReplayGluingRows.Blo\
      ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28 v02980/EN.Certificate.ReplayG\
      luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48;v06291/EN.Certif\
      icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08\
      740/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove96 v12538/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove126 v12632/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove155;v02610/EN.Certificate.ReplayGluingRows.Block089.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28 v02906/EN.Certificate.ReplayGluingRow\
      s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v06270/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08726/EN.C\
      ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
      6 v12535/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove127 v12628/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove156;v01431/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove23 v02261/EN.Certificate.ReplayGluingRows.Block0\
      89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43;v07078/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v08650/EN.Certifica\
      te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v0978\
      5/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove133 v09960/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove159;v01389/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove23 v02182/EN.Certificate.ReplayGluingRows.Block089.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43;v07024/EN.Certificate.ReplayGluingRows.\
      Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v08563/EN.Certificate.Repl\
      ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v09770/EN.Ce\
      rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
      3 v09967/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove159;v07084/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove70 v08589/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove101 v09774/EN.Certificate.ReplayGluingRows.Block0\
      89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v09974/EN.Certificate.ReplayGlu\
      ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v01352/EN.Certifi\
      cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24 v021\
      29/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove44;v07057/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove71 v08636/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove102 v09781/EN.Certificate.ReplayGluingRows.Block089.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v09953/EN.Certificate.ReplayGluingRows\
      .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v02530/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2 v02741/EN.Ce\
      rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35\
      \x3bv05471/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove72 v09567/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove104 v06375/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0001.maskMove135 v09699/EN.Certificate.ReplayGluingRows.Bloc\
      k089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v02542/EN.Certificate.ReplayG\
      luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4 v02754/EN.Certifi\
      cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v054\
      35/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove72 v09548/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove103 v06291/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove135 v09678/EN.Certificate.ReplayGluingRows.Block089.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v02540/EN.Certificate.ReplayGluingRow\
      s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6 v02681/EN.Certificate.Rep\
      layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v05485/EN.Ce\
      rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
      2 v09560/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove104 v06389/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove135 v09692/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove160;v05459/EN.Certificate.ReplayGluingRows.Block\
      089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v09553/EN.Certificate.ReplayGlu\
      ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v06326/EN.Certifi\
      cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v09\
      685/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove160;v07601/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove74 v12753/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove105 v10380/EN.Certificate.ReplayGluingRows.Block089.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v13611/EN.Certificate.ReplayGluingRo\
      ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1 = true

theorem Row003From000Slice0Cell0 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell1 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell2 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell3 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell4 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell5 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell6 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell7 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell8 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell9 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell10 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell11 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell12 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell13 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell14 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell15 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0 : ∀ j : Fin (indexSliceWidth 31 (0 : Fin ((31 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row003From000Slice0Cell0
  · exact Row003From000Slice0Cell1
  · exact Row003From000Slice0Cell2
  · exact Row003From000Slice0Cell3
  · exact Row003From000Slice0Cell4
  · exact Row003From000Slice0Cell5
  · exact Row003From000Slice0Cell6
  · exact Row003From000Slice0Cell7
  · exact Row003From000Slice0Cell8
  · exact Row003From000Slice0Cell9
  · exact Row003From000Slice0Cell10
  · exact Row003From000Slice0Cell11
  · exact Row003From000Slice0Cell12
  · exact Row003From000Slice0Cell13
  · exact Row003From000Slice0Cell14
  · exact Row003From000Slice0Cell15

theorem Row003From000Slice1Cell0 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell1 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell2 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell3 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell4 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell5 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell6 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell7 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell8 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell9 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell10 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell11 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell12 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell13 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell14 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1 : ∀ j : Fin (indexSliceWidth 31 (1 : Fin ((31 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row003From000Slice1Cell0
  · exact Row003From000Slice1Cell1
  · exact Row003From000Slice1Cell2
  · exact Row003From000Slice1Cell3
  · exact Row003From000Slice1Cell4
  · exact Row003From000Slice1Cell5
  · exact Row003From000Slice1Cell6
  · exact Row003From000Slice1Cell7
  · exact Row003From000Slice1Cell8
  · exact Row003From000Slice1Cell9
  · exact Row003From000Slice1Cell10
  · exact Row003From000Slice1Cell11
  · exact Row003From000Slice1Cell12
  · exact Row003From000Slice1Cell13
  · exact Row003From000Slice1Cell14

theorem Row003From000Tail : ∀ j : Fin 31, Row003From000Claim (indexAfter (n := 34) 3 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row003From000Slice0
  · exact Row003From000Slice1

theorem Row003From000Check : ∀ j : Fin 34, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 34) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block089.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows000From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01372 v02149;v01309 v02065;v02675 v02979;v02717 v03055;v02738 v03000;v02586 v02882;v\
      02678 v02982;v06235 v08705 v12559 v12689;v06312 v08796 v12578 v12742;v02723 v03058;v0636\
      1 v08901 v12566 v12735;v02741 v03001;v06375 v08880 v12573 v12717;v02592 v02885;v06340 v0\
      8831 v12528 v12621;v01389 v02182;v07024 v08563 v09774 v10016;v01373 v02150;v07011 v0853\
      8 v09758 v10030;v07031 v08544 v09785 v10037;v01310 v02066;v07017 v08556 v09765 v09995;v0\
      2546 v02757;v05428 v09560 v06277 v09725;v02516 v02775;v05409 v09534 v06256 v09706;v0252\
      7 v02702;v05442 v09567 v06284 v09720;v05421 v09541 v06263 v09713;v07581 v12766 v10333 v1\
      3592"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01372/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove23 v02149/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove43;v01309/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove24 v02065/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove44;v02675/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove28 v02979/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v02717/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v03055/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v02738/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v03000/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48;v02586/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v02882/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v02678\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2\
    8 v02982/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove47;v06235/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove65 v08705/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove96 v12559/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove128 v12689/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove156;v06312/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08796/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12578/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v12742/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v02723/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v03058/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v06361/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v089\
    01/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    96 v12566/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove127 v12735/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove156;v02741/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove28 v03001/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove48;v06375/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove65 v08880/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12573/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v12717/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v02592/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v02885/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v06340/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08831/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12\
    528/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e127 v12621/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove156;v01389/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove24 v02182/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove44;v07024/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove71 v08563/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove102 v09774/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v10016/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v01373/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v02150/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43;v07011/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v08538/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v09758/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    1 v10030/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove159;v07031/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove70 v08544/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove101 v09785/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove131 v10037/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove159;v01310/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24 v02066/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44;v07017/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v08556/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v09765/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v09995/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v02546/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v0\
    2757/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve36;v05428/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove72 v09560/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove103 v06277/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove135 v09725/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove160;v02516/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove4 v02775/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v05409/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v09534/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v06256/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v09706/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v02527/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6 v02702/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v\
    05442/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove72 v09567/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove103 v06284/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove135 v09720/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove160;v05421/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove72 v09541/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove103 v06263/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v09713/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v07581/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v12766/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10333/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v13592/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1 = true

theorem Row004From000Slice0Cell0 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell1 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell2 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell3 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell4 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell5 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell6 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell7 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell8 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell9 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell10 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell11 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell12 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell13 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell14 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell15 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0 : ∀ j : Fin (indexSliceWidth 30 (0 : Fin ((30 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row004From000Slice0Cell0
  · exact Row004From000Slice0Cell1
  · exact Row004From000Slice0Cell2
  · exact Row004From000Slice0Cell3
  · exact Row004From000Slice0Cell4
  · exact Row004From000Slice0Cell5
  · exact Row004From000Slice0Cell6
  · exact Row004From000Slice0Cell7
  · exact Row004From000Slice0Cell8
  · exact Row004From000Slice0Cell9
  · exact Row004From000Slice0Cell10
  · exact Row004From000Slice0Cell11
  · exact Row004From000Slice0Cell12
  · exact Row004From000Slice0Cell13
  · exact Row004From000Slice0Cell14
  · exact Row004From000Slice0Cell15

theorem Row004From000Slice1Cell0 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell1 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell2 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell3 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell4 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell5 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell6 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell7 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell8 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell9 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell10 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell11 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell12 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell13 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1 : ∀ j : Fin (indexSliceWidth 30 (1 : Fin ((30 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row004From000Slice1Cell0
  · exact Row004From000Slice1Cell1
  · exact Row004From000Slice1Cell2
  · exact Row004From000Slice1Cell3
  · exact Row004From000Slice1Cell4
  · exact Row004From000Slice1Cell5
  · exact Row004From000Slice1Cell6
  · exact Row004From000Slice1Cell7
  · exact Row004From000Slice1Cell8
  · exact Row004From000Slice1Cell9
  · exact Row004From000Slice1Cell10
  · exact Row004From000Slice1Cell11
  · exact Row004From000Slice1Cell12
  · exact Row004From000Slice1Cell13

theorem Row004From000Tail : ∀ j : Fin 30, Row004From000Claim (indexAfter (n := 34) 4 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row004From000Slice0
  · exact Row004From000Slice1

theorem Row004From000Check : ∀ j : Fin 34, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 34) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v01293 v02049;v02662 v02958;v02641 v03034;v02675 v02958;v02565 v02861;v02665 v02961;v0624\
    2 v08698 v12556 v12685;v06319 v08789 v12559 v12689;v02647 v03037;v06368 v08894 v12549 v12703;v\
    02681 v02959;v06389 v08873 v12559 v12696;v02571 v02864;v06347 v08824 v12521 v12614;v01352 v021\
    29;v07057 v08636 v09754 v09883;v01310 v02066;v07017 v08556 v09747 v09890;v07064 v08582 v09754 \
    v09897;v01294 v02050;v07044 v08630 v09747 v09876;v02546 v02678;v05428 v09527 v06235 v09659;v02\
    535 v02699;v05416 v09513 v06214 v09638;v02542 v02665;v05435 v09527 v06242 v09652;v05421 v0952\
    0 v06221 v09645;v07612 v12785 v10300 v13512"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01293/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove23 v02049/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove43;v02662/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove27 v02958/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove47;v02641/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove27 v03034/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v02675/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v02958/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48;v02565/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v02861/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v02665/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28 v02961/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v0624\
    2/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    5 v08698/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove96 v12556/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove127 v12685/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove156;v06319/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove65 v08789/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove96 v12559/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v12689/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v02647/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v03037/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v06368/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08894/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12549/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v12\
    703/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e155;v02681/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove27 v02959/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove48;v06389/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove65 v08873/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove96 v12559/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove127 v12696/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v02571/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v02864/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47;v06347/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08824/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12521/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v12614/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v\
    01352/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove23 v02129/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove43;v07057/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove70 v08636/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove101 v09754/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove134 v09883/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove159;v01310/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v02066/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43;v07017/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v08556/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v09747/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v09890/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v0706\
    4/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    0 v08582/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove101 v09754/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove133 v09897/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove159;v01294/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove23 v02050/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove43;v07044/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v08630/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v09747/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v09876/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v02546/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02678/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v05428/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v09\
    527/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e103 v06235/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove135 v09659/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove160;v02535/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove5 v02699/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove35;v05416/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove72 v09513/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v06214/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v09638/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v02542/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02665/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v05435/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v09527/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 \
    v06242/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move135 v09652/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove160;v05421/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove73 v09520/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove103 v06221/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove135 v09645/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v07612/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v12785/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10300/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v13512/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1 = true

theorem Row005From000Slice0Cell0 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell1 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell2 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell3 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell4 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell5 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell6 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell7 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell8 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell9 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell10 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell11 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell12 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell13 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell14 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell15 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0 : ∀ j : Fin (indexSliceWidth 29 (0 : Fin ((29 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row005From000Slice0Cell0
  · exact Row005From000Slice0Cell1
  · exact Row005From000Slice0Cell2
  · exact Row005From000Slice0Cell3
  · exact Row005From000Slice0Cell4
  · exact Row005From000Slice0Cell5
  · exact Row005From000Slice0Cell6
  · exact Row005From000Slice0Cell7
  · exact Row005From000Slice0Cell8
  · exact Row005From000Slice0Cell9
  · exact Row005From000Slice0Cell10
  · exact Row005From000Slice0Cell11
  · exact Row005From000Slice0Cell12
  · exact Row005From000Slice0Cell13
  · exact Row005From000Slice0Cell14
  · exact Row005From000Slice0Cell15

theorem Row005From000Slice1Cell0 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell1 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell2 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell3 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell4 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell5 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell6 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell7 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell8 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell9 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell10 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell11 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell12 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1 : ∀ j : Fin (indexSliceWidth 29 (1 : Fin ((29 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row005From000Slice1Cell0
  · exact Row005From000Slice1Cell1
  · exact Row005From000Slice1Cell2
  · exact Row005From000Slice1Cell3
  · exact Row005From000Slice1Cell4
  · exact Row005From000Slice1Cell5
  · exact Row005From000Slice1Cell6
  · exact Row005From000Slice1Cell7
  · exact Row005From000Slice1Cell8
  · exact Row005From000Slice1Cell9
  · exact Row005From000Slice1Cell10
  · exact Row005From000Slice1Cell11
  · exact Row005From000Slice1Cell12

theorem Row005From000Tail : ∀ j : Fin 29, Row005From000Claim (indexAfter (n := 34) 5 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row005From000Slice0
  · exact Row005From000Slice1

theorem Row005From000Check : ∀ j : Fin 34, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 34) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block089.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows000From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03234 v03480;v03246 v03492;v03176 v03422;v03176 v03422;v03235 v03481;v09094 v12025 v128\
    49 v13164;v09099 v12030 v12855 v13170;v03247 v03493;v09105 v12056 v12868 v13183;v03177 v03423;\
    v09118 v12049 v12861 v13176;v03177 v03423;v09118 v12049 v12861 v13176;v02697 v03001;v08325 v08\
    880 v09939 v10171;v02676 v02980;v08260 v08740 v09918 v10150;v08284 v08782 v09925 v10157;v0266\
    3 v02959;v08320 v08873 v09932 v10164;v02697 v03001;v08325 v09939 v08880 v10171;v02676 v02980;v\
    08260 v09918 v08740 v10150;v02663 v02959;v08320 v09932 v08873 v10164;v08284 v09925 v08782 v101\
    57;v10281 v13465 v13472 v14615"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03234/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove29 v03480/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove49;v03246/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove29 v03492/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove49;v03176/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove30 v03422/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50;v03176/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32 v03422/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52;v03235/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29 v03481/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49;v09094/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12025/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v128\
    49/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    129 v13164/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove157;v09099/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove66 v12030/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove97 v12855/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove129 v13170/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove157;v03247/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29 v03493/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49;v09105/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12056/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12868/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v13183/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v03177/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30 v\
    03423/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove50;v09118/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove66 v12049/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove97 v12861/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove129 v13176/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove157;v03177/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove32 v03423/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52;v09118/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v12049/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12861/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13176/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v02697/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26 v03001/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;\
    v08325/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move78 v08880/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove108 v09939/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove137 v10171/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove162;v02676/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove26 v02980/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v08260/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v08740/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09918/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10150/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v08284/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08782/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09\
    925/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e137 v10157/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove162;v02663/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove26 v02959/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove45;v08320/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove78 v08873/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove108 v09932/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10164/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02697/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v03001/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08325/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09939/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08880/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    8 v10171/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove164;v02676/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove12 v02980/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove37;v08260/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove79 v09918/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove109 v08740/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10150/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v02663/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02959/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08320/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09932/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08873/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v1\
    0164/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve164;v08284/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove80 v09925/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove109 v08782/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove138 v10157/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove164;v10281/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove81 v13465/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v13472/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v14615/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1 = true

theorem Row006From000Slice0Cell0 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell1 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell2 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell3 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell4 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell5 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell6 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell7 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell8 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell9 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell10 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell11 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell12 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell13 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell14 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell15 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0 : ∀ j : Fin (indexSliceWidth 28 (0 : Fin ((28 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row006From000Slice0Cell0
  · exact Row006From000Slice0Cell1
  · exact Row006From000Slice0Cell2
  · exact Row006From000Slice0Cell3
  · exact Row006From000Slice0Cell4
  · exact Row006From000Slice0Cell5
  · exact Row006From000Slice0Cell6
  · exact Row006From000Slice0Cell7
  · exact Row006From000Slice0Cell8
  · exact Row006From000Slice0Cell9
  · exact Row006From000Slice0Cell10
  · exact Row006From000Slice0Cell11
  · exact Row006From000Slice0Cell12
  · exact Row006From000Slice0Cell13
  · exact Row006From000Slice0Cell14
  · exact Row006From000Slice0Cell15

theorem Row006From000Slice1Cell0 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell1 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell2 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell3 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell4 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell5 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell6 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell7 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell8 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell9 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell10 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell11 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1 : ∀ j : Fin (indexSliceWidth 28 (1 : Fin ((28 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row006From000Slice1Cell0
  · exact Row006From000Slice1Cell1
  · exact Row006From000Slice1Cell2
  · exact Row006From000Slice1Cell3
  · exact Row006From000Slice1Cell4
  · exact Row006From000Slice1Cell5
  · exact Row006From000Slice1Cell6
  · exact Row006From000Slice1Cell7
  · exact Row006From000Slice1Cell8
  · exact Row006From000Slice1Cell9
  · exact Row006From000Slice1Cell10
  · exact Row006From000Slice1Cell11

theorem Row006From000Tail : ∀ j : Fin 28, Row006From000Claim (indexAfter (n := 34) 6 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row006From000Slice0
  · exact Row006From000Slice1

theorem Row006From000Check : ∀ j : Fin 34, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 34) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v03247 v03493;v09105 v12056 v12979 v13338;v09\
    130 v12079 v12998 v13357;v03263 v03509;v09142 v12132 v13024 v13383;v03198 v03444;v09147 v1212\
    5 v13017 v13376;v03198 v03444;v09147 v12125 v13017 v13376;v02752 v03077;v08267 v08754 v10002 v\
    10197;v02718 v03056;v08227 v08712 v09981 v10178;v08239 v08719 v09988 v10185;v02642 v03035;v082\
    53 v08747 v09995 v10192;v02752 v03077;v08267 v10002 v08754 v10197;v02718 v03056;v08227 v09981 \
    v08712 v10178;v02642 v03035;v08253 v09995 v08747 v10192;v08239 v09988 v08719 v10185;v10319 v13\
    533 v13538 v14644"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03262/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove29 v03508/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove49;v03197/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove30 v03443/EN.Certificate.ReplayGluingRows.Bloc\
      k089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50;v03197/EN.Certificate.ReplayGl\
      uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32 v03443/EN.Certifi\
      cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52;v032\
      47/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove30 v03493/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove50;v09105/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove67 v12056/EN.Certificate.ReplayGluingRows.Block089.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v12979/EN.Certificate.ReplayGluingRows.B\
      lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v13338/EN.Certificate.Repl\
      ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v09130/EN.Ce\
      rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
      6 v12079/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove97 v12998/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0001.maskMove129 v13357/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0001.maskMove157;v03263/EN.Certificate.ReplayGluingRows.Block0\
      89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29 v03509/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49;v09142/EN.Certifica\
      te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12132\
      /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move97 v13024/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0001.maskMove129 v13383/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0001.maskMove157;v03198/EN.Certificate.ReplayGluingRows.Block089.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30 v03444/EN.Certificate.ReplayGluingRows.B\
      lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50;v09147/EN.Certificate.Repla\
      yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12125/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v\
      13017/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
      .maskMove129 v13376/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0001.maskMove157;v03198/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove32 v03444/EN.Certificate.ReplayGluingRows.Block089.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52;v09147/EN.Certificate.ReplayGluingR\
      ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12125/EN.Certificate.\
      ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v13017/E\
      N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve130 v13376/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0001.maskMove158;v02752/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove25 v03077/EN.Certificate.ReplayGluingRows.Block089.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v08267/EN.Certificate.ReplayGluingRows.Blo\
      ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v08754/EN.Certificate.ReplayG\
      luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v10002/EN.Certi\
      ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v\
      10197/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
      .maskMove162;v02718/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove25 v03056/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove45;v08227/EN.Certificate.ReplayGluingRows.Block089.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v08712/EN.Certificate.ReplayGluingRo\
      ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09981/EN.Certificate.\
      ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10178/E\
      N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve162;v08239/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove77 v08719/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove108 v09988/EN.Certificate.ReplayGluingRows.Block089.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10185/EN.Certificate.ReplayGluingRows.Bl\
      ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02642/EN.Certificate.Repla\
      yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v03035/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v\
      08253/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove77 v08747/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove108 v09995/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove137 v10192/EN.Certificate.ReplayGluingRows.Block089.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v02752/EN.Certificate.ReplayGluing\
      Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v03077/EN.Certificate\
      .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08267/E\
      N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve79 v10002/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove109 v08754/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove138 v10197/EN.Certificate.ReplayGluingRows.Block089.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v02718/EN.Certificate.ReplayGluingRows.Bl\
      ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v03056/EN.Certificate.Replay\
      GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08227/EN.Certi\
      ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v0\
      9981/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove109 v08712/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0001.maskMove138 v10178/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove164;v02642/EN.Certificate.ReplayGluingRows.Block089.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v03035/EN.Certificate.ReplayGluingR\
      ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08253/EN.Certificate.\
      ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v09995/EN\
      .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e109 v08747/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove138 v10192/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove164;v08239/EN.Certificate.ReplayGluingRows.Block089.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v09988/EN.Certificate.ReplayGluingRows.Blo\
      ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08719/EN.Certificate.Replay\
      GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10185/EN.Cert\
      ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;\
      v10319/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove81 v13533/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove110 v13538/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove140 v14644/EN.Certificate.ReplayGluingRows.Block089\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1 = true

theorem Row007From000Slice0Cell0 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell1 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell2 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell3 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell4 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell5 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell6 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell7 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell8 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell9 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell10 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell11 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell12 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell13 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell14 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell15 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0 : ∀ j : Fin (indexSliceWidth 27 (0 : Fin ((27 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row007From000Slice0Cell0
  · exact Row007From000Slice0Cell1
  · exact Row007From000Slice0Cell2
  · exact Row007From000Slice0Cell3
  · exact Row007From000Slice0Cell4
  · exact Row007From000Slice0Cell5
  · exact Row007From000Slice0Cell6
  · exact Row007From000Slice0Cell7
  · exact Row007From000Slice0Cell8
  · exact Row007From000Slice0Cell9
  · exact Row007From000Slice0Cell10
  · exact Row007From000Slice0Cell11
  · exact Row007From000Slice0Cell12
  · exact Row007From000Slice0Cell13
  · exact Row007From000Slice0Cell14
  · exact Row007From000Slice0Cell15

theorem Row007From000Slice1Cell0 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell1 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell2 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell3 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell4 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell5 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell6 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell7 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell8 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell9 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell10 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1 : ∀ j : Fin (indexSliceWidth 27 (1 : Fin ((27 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row007From000Slice1Cell0
  · exact Row007From000Slice1Cell1
  · exact Row007From000Slice1Cell2
  · exact Row007From000Slice1Cell3
  · exact Row007From000Slice1Cell4
  · exact Row007From000Slice1Cell5
  · exact Row007From000Slice1Cell6
  · exact Row007From000Slice1Cell7
  · exact Row007From000Slice1Cell8
  · exact Row007From000Slice1Cell9
  · exact Row007From000Slice1Cell10

theorem Row007From000Tail : ∀ j : Fin 27, Row007From000Claim (indexAfter (n := 34) 7 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row007From000Slice0
  · exact Row007From000Slice1

theorem Row007From000Check : ∀ j : Fin 34, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 34) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block089.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows008From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03163 v03409;v03177 v03423;v09118 v12049 v12894 v13253;v09135 v12072 v1\
    2901 v13260;v03198 v03444;v09147 v12125 v12922 v13281;v03148 v03394;v09161 v12114 v12908 v1326\
    7;v03164 v03410;v09173 v12120 v12915 v13274;v02752 v02982;v08267 v08705 v09848 v10105;v02739 v\
    03003;v08234 v08663 v09827 v10084;v08239 v08670 v09834 v10091;v02676 v02961;v08260 v08698 v098\
    41 v10098;v02608 v02904;v08308 v09897 v08859 v10131;v02587 v02883;v08246 v09876 v08733 v10124;\
    v02566 v02862;v08301 v09890 v08852 v10124;v08279 v09883 v08775 v10131;v10326 v13484 v13578 v14\
    622"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove29 v03393/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove49;v03163/EN.Certificate.ReplayGluingRows.Block089.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove29 v03409/EN.Certificate.ReplayGluingRows.Blo\
      ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49;v03177/EN.Certificate.ReplayG\
      luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29 v03423/EN.Certif\
      icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49;v09\
      118/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove67 v12049/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove98 v12894/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove129 v13253/EN.Certificate.ReplayGluingRows.Block089.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v09135/EN.Certificate.ReplayGluingRow\
      s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12072/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12901/EN.C\
      ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
      29 v13260/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove157;v03198/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove29 v03444/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove49;v09147/EN.Certificate.ReplayGluingRows.Block0\
      89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12125/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12922/EN.Certifica\
      te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v1328\
      1/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove157;v03148/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove29 v03394/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove49;v09161/EN.Certificate.ReplayGluingRows.Block089.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12114/EN.Certificate.ReplayGluingRows.B\
      lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12908/EN.Certificate.Repla\
      yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v13267/EN.Cer\
      tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157\
      \x3bv03164/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove29 v03410/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove49;v09173/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove66 v12120/EN.Certificate.ReplayGluingRows.Block0\
      89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12915/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v13274/EN.Certific\
      ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v027\
      52/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove26 v02982/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove46;v08267/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove78 v08705/EN.Certificate.ReplayGluingRows.Block089.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09848/EN.Certificate.ReplayGluingRows.\
      Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10105/EN.Certificate.Rep\
      layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02739/EN.C\
      ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2\
      6 v03003/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove46;v08234/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove78 v08663/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove108 v09827/EN.Certificate.ReplayGluingRows.Block08\
      9.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10084/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v08239/EN.Certific\
      ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v0867\
      0/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove108 v09834/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove137 v10091/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove162;v02676/EN.Certificate.ReplayGluingRows.Block089.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v02961/EN.Certificate.ReplayGluingRows\
      .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46;v08260/EN.Certificate.Rep\
      layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08698/EN.Ce\
      rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
      8 v09841/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove137 v10098/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove162;v02608/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove12 v02904/EN.Certificate.ReplayGluingRows.Block0\
      89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08308/EN.Certificate.ReplayGlui\
      ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09897/EN.Certifica\
      te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v0885\
      9/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove138 v10131/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove165;v02587/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove11 v02883/EN.Certificate.ReplayGluingRows.Block089.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08246/EN.Certificate.ReplayGluingRows.\
      Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v09876/EN.Certificate.Repl\
      ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08733/EN.Ce\
      rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
      8 v10124/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove164;v02566/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove11 v02862/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove37;v08301/EN.Certificate.ReplayGluingRows.Block08\
      9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v09890/EN.Certificate.ReplayGluin\
      gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08852/EN.Certifica\
      te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v1012\
      4/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove165;v08279/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove80 v09883/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove109 v08775/EN.Certificate.ReplayGluingRows.Block089.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10131/EN.Certificate.ReplayGluingRows\
      .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v10326/EN.Certificate.Re\
      playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v13484/EN.C\
      ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
      11 v13578/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove139 v14622/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0001.maskMove167"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1 = true

theorem Row008From000Slice0Cell0 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell1 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell2 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell3 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell4 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell5 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell6 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell7 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell8 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell9 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell10 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell11 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell12 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell13 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell14 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell15 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0 : ∀ j : Fin (indexSliceWidth 26 (0 : Fin ((26 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row008From000Slice0Cell0
  · exact Row008From000Slice0Cell1
  · exact Row008From000Slice0Cell2
  · exact Row008From000Slice0Cell3
  · exact Row008From000Slice0Cell4
  · exact Row008From000Slice0Cell5
  · exact Row008From000Slice0Cell6
  · exact Row008From000Slice0Cell7
  · exact Row008From000Slice0Cell8
  · exact Row008From000Slice0Cell9
  · exact Row008From000Slice0Cell10
  · exact Row008From000Slice0Cell11
  · exact Row008From000Slice0Cell12
  · exact Row008From000Slice0Cell13
  · exact Row008From000Slice0Cell14
  · exact Row008From000Slice0Cell15

theorem Row008From000Slice1Cell0 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell1 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell2 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell3 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell4 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell5 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell6 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell7 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell8 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell9 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1 : ∀ j : Fin (indexSliceWidth 26 (1 : Fin ((26 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row008From000Slice1Cell0
  · exact Row008From000Slice1Cell1
  · exact Row008From000Slice1Cell2
  · exact Row008From000Slice1Cell3
  · exact Row008From000Slice1Cell4
  · exact Row008From000Slice1Cell5
  · exact Row008From000Slice1Cell6
  · exact Row008From000Slice1Cell7
  · exact Row008From000Slice1Cell8
  · exact Row008From000Slice1Cell9

theorem Row008From000Tail : ∀ j : Fin 26, Row008From000Claim (indexAfter (n := 34) 8 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row008From000Slice0
  · exact Row008From000Slice1

theorem Row008From000Check : ∀ j : Fin 34, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 34) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v03147 v03393;v03177 v03423;v09118 v12049 v12894 v13253;v09135 v12072 v12901 v13\
      260;v03198 v03444;v09147 v12125 v12922 v13281;v03164 v03410;v09173 v12120 v12915 v13274;\
      v03148 v03394;v09161 v12114 v12908 v13267;v02608 v02904;v08308 v08859 v09897 v10131;v025\
      87 v02883;v08246 v08733 v09876 v10124;v08279 v08775 v09883 v10131;v02566 v02862;v08301 v\
      08852 v09890 v10124;v02752 v02982;v08267 v09848 v08705 v10105;v02739 v03003;v08234 v0982\
      7 v08663 v10084;v02676 v02961;v08260 v09841 v08698 v10098;v08239 v09834 v08670 v10091;v1\
      0340 v13545 v13491 v14627"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove31 v03393/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove51;v03177/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove31 v03423/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove51;v09118/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12049/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12894/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13253/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v09135/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v12072/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12901/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v132\
    60/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    158;v03198/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove31 v03444/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove51;v09147/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove68 v12125/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove99 v12922/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove130 v13281/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v03164/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31 v03410/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51;v09173/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v12120/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12915/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13274/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v0\
    3148/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve31 v03394/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove51;v09161/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove68 v12114/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove99 v12908/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove130 v13267/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove158;v02608/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26 v02904/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v08308/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08859/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09897/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10131/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v02587/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 \
    v02883/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move45;v08246/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove77 v08733/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove108 v09876/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove137 v10124/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove162;v08279/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08775/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09883/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10131/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02566/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v02862/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v08301/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v088\
    52/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    108 v09890/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove137 v10124/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove163;v02752/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove12 v02982/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove38;v08267/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove80 v09848/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08705/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10105/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v02739/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v03003/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v08234/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09827/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 \
    v08663/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move138 v10084/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove164;v02676/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove11 v02961/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove38;v08260/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove80 v09841/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08698/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10098/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v08239/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09834/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08670/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10091/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v1\
    0340/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve81 v13545/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove110 v13491/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove140 v14627/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove168"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1 = true

theorem Row009From000Slice0Cell0 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell1 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell2 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell3 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell4 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell5 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell6 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell7 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell8 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell9 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell10 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell11 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell12 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell13 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell14 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell15 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0 : ∀ j : Fin (indexSliceWidth 25 (0 : Fin ((25 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row009From000Slice0Cell0
  · exact Row009From000Slice0Cell1
  · exact Row009From000Slice0Cell2
  · exact Row009From000Slice0Cell3
  · exact Row009From000Slice0Cell4
  · exact Row009From000Slice0Cell5
  · exact Row009From000Slice0Cell6
  · exact Row009From000Slice0Cell7
  · exact Row009From000Slice0Cell8
  · exact Row009From000Slice0Cell9
  · exact Row009From000Slice0Cell10
  · exact Row009From000Slice0Cell11
  · exact Row009From000Slice0Cell12
  · exact Row009From000Slice0Cell13
  · exact Row009From000Slice0Cell14
  · exact Row009From000Slice0Cell15

theorem Row009From000Slice1Cell0 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell1 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell2 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell3 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell4 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell5 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell6 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell7 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell8 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1 : ∀ j : Fin (indexSliceWidth 25 (1 : Fin ((25 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row009From000Slice1Cell0
  · exact Row009From000Slice1Cell1
  · exact Row009From000Slice1Cell2
  · exact Row009From000Slice1Cell3
  · exact Row009From000Slice1Cell4
  · exact Row009From000Slice1Cell5
  · exact Row009From000Slice1Cell6
  · exact Row009From000Slice1Cell7
  · exact Row009From000Slice1Cell8

theorem Row009From000Tail : ∀ j : Fin 25, Row009From000Claim (indexAfter (n := 34) 9 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row009From000Slice0
  · exact Row009From000Slice1

theorem Row009From000Check : ∀ j : Fin 34, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 34) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block089.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block089.Rows008From000

open EN.Certificate.ReplayGluingRows.Block089
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v03236 v03482;v09098 v12029 v12853 v13168;v09104 v12035 v12859 v13174;v03248 v03494;\
    v09110 v12061 v12872 v13187;v03178 v03424;v09124 v12055 v12866 v13181;v03178 v03424;v09124 v12\
    055 v12866 v13181;v02700 v03004;v08327 v08882 v09941 v10173;v02679 v02983;v08264 v08742 v0992\
    0 v10152;v08286 v08784 v09927 v10159;v02666 v02962;v08322 v08875 v09934 v10166;v02700 v03004;v\
    08327 v09941 v08882 v10173;v02679 v02983;v08264 v09920 v08742 v10152;v02666 v02962;v08322 v099\
    34 v08875 v10166;v08286 v09927 v08784 v10159;v10287 v13471 v13478 v14620"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v03236/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove29 v03482/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove49;v09098/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove66 v12029/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove97 v12853/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v13168/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v09104/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12035/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12859/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v13174/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v03248/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29 v03\
    494/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e49;v09110/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove66 v12061/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove97 v12872/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove129 v13187/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove157;v03178/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove30 v03424/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50;v09124/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v12055/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12866/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v13181/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v03178/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32 v03424/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52;v0\
    9124/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve68 v12055/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove99 v12866/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove130 v13181/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove158;v02700/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove26 v03004/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove45;v08327/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08882/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09941/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10173/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02679/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26 v02983/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v08264/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 \
    v08742/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move108 v09920/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove137 v10152/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove162;v08286/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove78 v08784/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove108 v09927/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10159/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02666/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26 v02962/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v08322/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08875/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09934/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v1\
    0166/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve162;v02700/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove12 v03004/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove37;v08327/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove80 v09941/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove109 v08882/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove138 v10173/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v02679/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02983/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08264/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v09920/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08742/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10152\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    4;v02666/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove12 v02962/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove37;v08322/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove80 v09934/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove109 v08875/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove138 v10166/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v08286/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09927/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08784/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10159/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v10287/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v13471/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v\
    13478/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove139 v14620/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove166"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1 = true

theorem Row010From000Slice0Cell0 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell1 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell2 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell3 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell4 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell5 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell6 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell7 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell8 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell9 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell10 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell11 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell12 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell13 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell14 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell15 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0 : ∀ j : Fin (indexSliceWidth 24 (0 : Fin ((24 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row010From000Slice0Cell0
  · exact Row010From000Slice0Cell1
  · exact Row010From000Slice0Cell2
  · exact Row010From000Slice0Cell3
  · exact Row010From000Slice0Cell4
  · exact Row010From000Slice0Cell5
  · exact Row010From000Slice0Cell6
  · exact Row010From000Slice0Cell7
  · exact Row010From000Slice0Cell8
  · exact Row010From000Slice0Cell9
  · exact Row010From000Slice0Cell10
  · exact Row010From000Slice0Cell11
  · exact Row010From000Slice0Cell12
  · exact Row010From000Slice0Cell13
  · exact Row010From000Slice0Cell14
  · exact Row010From000Slice0Cell15

theorem Row010From000Slice1Cell0 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell1 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell2 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell3 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell4 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0000.template31
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell5 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell6 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell7 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1 : ∀ j : Fin (indexSliceWidth 24 (1 : Fin ((24 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row010From000Slice1Cell0
  · exact Row010From000Slice1Cell1
  · exact Row010From000Slice1Cell2
  · exact Row010From000Slice1Cell3
  · exact Row010From000Slice1Cell4
  · exact Row010From000Slice1Cell5
  · exact Row010From000Slice1Cell6
  · exact Row010From000Slice1Cell7

theorem Row010From000Tail : ∀ j : Fin 24, Row010From000Claim (indexAfter (n := 34) 10 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row010From000Slice0
  · exact Row010From000Slice1

theorem Row010From000Check : ∀ j : Fin 34, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 34) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v17852 v21573 v22917 v23281 v22917 v23281 v31350 v31699 v34785 v43757 v38456 v4387\
    4 v38456 v43874 v44907 v44947;v17853 v21574 v22918 v23282 v22926 v23291 v31352 v31701 v34780 v\
    43750 v38447 v43864 v38464 v43883 v44911 v44951;v09110 v12061 v12983 v13342;v17854 v21578 v229\
    22 v23288 v22929 v23296 v31357 v31707 v34786 v43762 v38460 v43881 v38467 v43889 v44909 v44949;\
    v09124 v12055 v12899 v13258;v17856 v21577 v22923 v23287 v22927 v23293 v31355 v31705 v34788 v43\
    761 v38462 v43880 v38468 v43887 v44898 v44938;v09124 v12055 v12899 v13258;v17856 v21577 v2292\
    3 v23287 v22927 v23293 v31355 v31705 v34788 v43761 v38462 v43880 v38468 v43887 v44898 v44938;v\
    06217 v08665 v12523 v12616;v18432 v22523 v22710 v26543 v25853 v26749 v32170 v32291 v28435 v382\
    57 v31377 v38797 v37221 v38907 v40974 v41037;v06238 v08707 v12560 v12690;v18434 v22526 v22713 \
    v26549 v25842 v26734 v32168 v32289 v28436 v38264 v31379 v38805 v37212 v38893 v40975 v41041;v18\
    436 v22527 v22717 v26550 v25849 v26742 v32169 v32290 v28439 v38259 v31379 v38800 v37218 v3890\
    0 v40975 v41040;v06245 v08700 v12557 v12686;v18438 v22530 v22714 v26551 v25858 v26760 v32172 v\
    32293 v28438 v38265 v31380 v38806 v37224 v38910 v40973 v41036;v06217 v08665 v12523 v12616;v184\
    32 v22710 v22523 v26543 v28435 v31377 v38257 v38797 v25853 v32170 v26749 v32291 v37221 v40974 \
    v38907 v41037;v06238 v08707 v12560 v12690;v18434 v22713 v22526 v26549 v28436 v31379 v38264 v38\
    805 v25842 v32168 v26734 v32289 v37212 v40975 v38893 v41041;v06245 v08700 v12557 v12686;v1843\
    8 v22714 v22530 v26551 v28438 v31380 v38265 v38806 v25858 v32172 v26760 v32293 v37224 v40973 v\
    38910 v41036;v18436 v22717 v22527 v26550 v28439 v31379 v38259 v38800 v25849 v32169 v26742 v322\
    90 v37218 v40975 v38900 v41040;v18710 v22956 v22957 v27015 v28534 v31408 v38288 v38833 v28545 \
    v38299 v31419 v38840 v40963 v45135 v45153 v45304"

/-- Consecutive entries of Row011From000Witnesses, part 0. -/
noncomputable def Row011From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;v17852/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Pa\
    rt0001.maskMove196 v21573/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove216 v22917/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove236 v23281/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove250 v22917/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v23281/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v31350/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v31699/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v34785/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v43757/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v38\
    456/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e375 v43874/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove389 v38456/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove403 v43874/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove420 v44907/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove437 v44947/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove454;v17853/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v21574/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22918/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v23282/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v22926/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v23291/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v\
    31352/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove291 v31701/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove313 v34780/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove332 v43750/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove354 v38447/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove375 v43864/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v38464/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v43883/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v44911/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v44951/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453;v09110/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12061/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 \
    v12983/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move184 v13342/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove194;v17854/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove196 v21578/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove216 v22922/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove236 v23288/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v22929/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v23296/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v31357/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v31707/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v34786/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v43762\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove35\
    3 v38460/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove375 v43881/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove389 v38467/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove403 v43889/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove420 v44909/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove436 v44949/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453;v09124/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12055/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v12899/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v13258/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v17856/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v2157\
    7/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    16 v22923/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove236 v23287/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove250 v22927/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove264 v23293/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove278 v31355/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove291 v31705/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v34788/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v43761/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v38462/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v43880/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v38468/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v43\
    887/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e420 v44898/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove437 v44938/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove454;v09124/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove87 v12055/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove146 v12899/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove185 v13258/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195;v17856/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v21577/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v22923/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v23287/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v22927/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v2\
    3293/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve279 v31355/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove293 v31705/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove315 v34788/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove334 v43761/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove356 v38462/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v43880/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v38468/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v43887/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v44898/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v44938/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455;v06217/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v\
    08665/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove141 v12523/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove178 v12616/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove191;v18432/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove201 v22523/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove221 v22710/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26543/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v25853/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v26749/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32170/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32291/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28435/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    6 v38257/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove358 v31377/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove378 v38797/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove391 v37221/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove405 v38907/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove422 v40974/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v41037/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v06238/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08707/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v12560/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v12690/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v1843\
    4/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    01 v22526/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove221 v22713/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove238 v26549/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove252 v25842/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove266 v26734/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove280 v32168/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32289/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28436/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v38264/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v31379/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v38805/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v37\
    212/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e405 v38893/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove422 v40975/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove439 v41041/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove456;v18436/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove201 v22527/EN.Certificate.ReplayGluingRows.Block089.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove221 v22717/EN.Certificate.ReplayGluingRows.Block089.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v26550/EN.Certificate.ReplayGluingRows.Bl\
    ock089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v25849/EN.Certificate.ReplayGluin\
    gRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v26742/EN.Certificate.Rep\
    layGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32169/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32290/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v\
    28439/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove336 v38259/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove358 v31379/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove378 v38800/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove391 v37218/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove405 v38900/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v40975/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v41040/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456;v06245/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08700/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v12557/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v12686/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;\
    v18438/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move201 v22530/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove221 v22714/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove238 v26551/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove252 v25858/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove266 v26760/EN.Certificate.ReplayGluingRows.Block089.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v32172/EN.Certificate.ReplayGluingRows.Block08\
    9.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v32293/EN.Certificate.ReplayGluingRows\
    .Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28438/EN.Certificate.ReplayGl\
    uingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v38265/EN.Certificate.\
    ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v31380/EN.Cert\
    ificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v38806\
    /EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    1 v37224/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove406 v38910/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove422 v40973/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove440 v41036/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove456;v06217/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove53 v08665/EN.Certificate.ReplayGluingRows.Block089.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v12523/EN.Certificate.ReplayGluingRows.Block0\
    89.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v12616/EN.Certificate.ReplayGluingRow\
    s.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186"

/-- Consecutive entries of Row011From000Witnesses, part 1. -/
noncomputable def Row011From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18432/EN.Certificate.ReplayG\
    luingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v22710/EN.Certificate\
    .ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22523/EN.Cer\
    tificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v2654\
    3/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    53 v28435/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove268 v31377/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove282 v38257/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove296 v38797/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove318 v25853/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove337 v32170/EN.Certificate.ReplayGluingRows.Block089.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v26749/EN.Certificate.ReplayGluingRows.Bloc\
    k089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v32291/EN.Certificate.ReplayGluingR\
    ows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v37221/EN.Certificate.Repla\
    yGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v40974/EN.Certifica\
    te.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v38907/EN.C\
    ertificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v41\
    037/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e457;v06238/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove53 v08707/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove112 v12560/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove173 v12690/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove187;v18434/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove202 v22713/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22526/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26549/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v28436/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v31379/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v38264/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v3\
    8805/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve318 v25842/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove337 v32168/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove360 v26734/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove379 v32289/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove393 v37212/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v40975/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v38893/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v41041/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457;v06245/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v08700/EN.Certifi\
    cate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v12557/EN\
    .Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v\
    12686/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove187;v18438/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove202 v22714/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove223 v22530/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove239 v26551/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove253 v28438/EN.Certificate.ReplayGluingRows.Block089.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v31380/EN.Certificate.ReplayGluingRows.Block089\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v38265/EN.Certificate.ReplayGluingRows.\
    Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v38806/EN.Certificate.ReplayGlu\
    ingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v25858/EN.Certificate.R\
    eplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v32172/EN.Certi\
    ficate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v26760/\
    EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    9 v32293/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove393 v37224/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove408 v40973/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove425 v38910/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove441 v41036/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove457;v18436/EN.Certificate.ReplayGluingRows.Block089.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v22717/EN.Certificate.ReplayGluingRows.Block\
    089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22527/EN.Certificate.ReplayGluingRo\
    ws.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v26550/EN.Certificate.Replay\
    GluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v28439/EN.Certificat\
    e.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v31379/EN.Ce\
    rtificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v382\
    59/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    296 v38800/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove318 v25849/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove337 v32169/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove360 v26742/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove379 v32290/EN.Certificate.ReplayGluingRows.Block089.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove393 v37218/EN.Certificate.ReplayGluingRows.Block089.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v40975/EN.Certificate.ReplayGluingRows.Blo\
    ck089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v38900/EN.Certificate.ReplayGluing\
    Rows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v41040/EN.Certificate.Repl\
    ayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457;v18710/EN.Certific\
    ate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22956/EN.\
    Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v2\
    2957/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve241 v27015/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove254 v28534/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove269 v31408/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove283 v38288/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove298 v38833/EN.Certificate.ReplayGluingRows.Block089.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v28545/EN.Certificate.ReplayGluingRows.Block089.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v38299/EN.Certificate.ReplayGluingRows.B\
    lock089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v31419/EN.Certificate.ReplayGlui\
    ngRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v38840/EN.Certificate.Re\
    playGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v40963/EN.Certif\
    icate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v45135/E\
    N.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 \
    v45153/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move443 v45304/EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove458"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row011From000WitnessesChunk0 ++ Row011From000WitnessesChunk1

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1 = true

theorem Row011From000Slice0Cell0 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell1 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell2 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell3 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell4 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell5 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell6 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell7 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell8 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell9 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell10 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell11 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell12 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell13 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell14 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell15 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0 : ∀ j : Fin (indexSliceWidth 23 (0 : Fin ((23 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row011From000Slice0Cell0
  · exact Row011From000Slice0Cell1
  · exact Row011From000Slice0Cell2
  · exact Row011From000Slice0Cell3
  · exact Row011From000Slice0Cell4
  · exact Row011From000Slice0Cell5
  · exact Row011From000Slice0Cell6
  · exact Row011From000Slice0Cell7
  · exact Row011From000Slice0Cell8
  · exact Row011From000Slice0Cell9
  · exact Row011From000Slice0Cell10
  · exact Row011From000Slice0Cell11
  · exact Row011From000Slice0Cell12
  · exact Row011From000Slice0Cell13
  · exact Row011From000Slice0Cell14
  · exact Row011From000Slice0Cell15

theorem Row011From000Slice1Cell0 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell1 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell2 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell3 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell4 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell5 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell6 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block089.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1 : ∀ j : Fin (indexSliceWidth 23 (1 : Fin ((23 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row011From000Slice1Cell0
  · exact Row011From000Slice1Cell1
  · exact Row011From000Slice1Cell2
  · exact Row011From000Slice1Cell3
  · exact Row011From000Slice1Cell4
  · exact Row011From000Slice1Cell5
  · exact Row011From000Slice1Cell6

theorem Row011From000Tail : ∀ j : Fin 23, Row011From000Claim (indexAfter (n := 34) 11 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row011From000Slice0
  · exact Row011From000Slice1

theorem Row011From000Check : ∀ j : Fin 34, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 34) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block089.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block089 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block089



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block089.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block089.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block089.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block089.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block089.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block089.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block089.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block089.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block089
end
end
