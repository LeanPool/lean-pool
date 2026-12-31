/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block091Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock091.B0001

/-! Check gluing witnesses and assemble the verified table for block 091. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock091.B0002 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows024From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v03152 v03398;v08457 v09067 v10521 v10815;v03168 v03414;v08384 v08962 \
    v10500 v10809;v08430 v09020 v10514 v10823;v10008 v13086 v12693 v13264;v09833 v13093 v12620 v13\
    271;v09994 v13102 v12707 v13285;v09959 v13097 v12700 v13278;v09924 v13079 v12688 v13257"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v03152/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove19 v03398/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove35;v08457/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v09067/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10521/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10815/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140;v03168/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03414/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08384/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v0896\
    2/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    4 v10500/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove114 v10809/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove140;v08430/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove60 v09020/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove83 v10514/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove114 v10823/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v10008/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13086/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v12693/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v13264/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09833/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13093/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v1\
    2620/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve115 v13271/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove141;v09994/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove62 v13102/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove87 v12707/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove116 v13285/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove141;v09959/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13097/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v12700/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v13278/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09924/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13079/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v12688\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    6 v13257/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove141"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;v17716 v17847 v19186 v19714 v19186 v19714 v21158 v21267 v32535 v3257\
    0 v32732 v32810 v32732 v32810 v33956 v34007;v08384 v08962 v10465 v10785;v17704 v17830 v19157 v\
    19676 v19151 v19669 v21139 v21263 v32528 v32563 v32731 v32809 v32713 v32791 v33938 v33989;v177\
    12 v17840 v19172 v19693 v19181 v19703 v21152 v21269 v32537 v32572 v32734 v32812 v32756 v32834 \
    v33959 v34010;v18336 v22429 v22315 v24404 v27688 v28773 v32329 v32850 v27597 v31664 v28420 v31\
    713 v38810 v38981 v38853 v39072;v18303 v22410 v22276 v24385 v27661 v28738 v32301 v32814 v2757\
    1 v31683 v28385 v31723 v38813 v38984 v38856 v39075;v18334 v22433 v22312 v24405 v27679 v28764 v\
    32314 v32835 v27605 v31694 v28428 v31726 v38815 v38986 v38858 v39077;v18324 v22411 v22300 v243\
    86 v27644 v28719 v32274 v32784 v27586 v31684 v28402 v31724 v38811 v38982 v38854 v39073;v18318 \
    v22417 v22293 v24377 v27668 v28746 v32293 v32805 v27562 v31656 v28375 v31705 v38800 v38979 v38\
    843 v39070"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v17716/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove177 v17847/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove200 v19186/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19714/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19186/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19714/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v21158/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v21267/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v3253\
    5/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    34 v32570/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove355 v32732/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove375 v32810/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove386 v32732/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove400 v32810/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove413 v33956/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v34007/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v08384/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08962/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v10465/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v10785/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v177\
    04/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    179 v17830/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove202 v19157/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove227 v19676/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove241 v19151/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove260 v19669/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove273 v21139/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v21263/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32528/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v32563/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v32731/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v32809/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v3\
    2713/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve400 v32791/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove413 v33938/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove427 v33989/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove443;v17712/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove178 v17840/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v19172/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19693/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19181/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19703/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v21152/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v21269/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 \
    v32537/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move335 v32572/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove356 v32734/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove375 v32812/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove386 v32756/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove400 v32834/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v33959/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v34010/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442;v18336/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22429/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22315/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v24404\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    2 v27688/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove261 v28773/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove274 v32329/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove294 v32850/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove315 v27597/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove337 v31664/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28420/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v31713/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v38810/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v38981/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38853/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v390\
    72/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    444;v18303/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove180 v22410/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove203 v22276/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove228 v24385/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove242 v27661/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove261 v28738/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32301/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v32814/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v27571/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31683/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28385/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v3\
    1723/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve389 v38813/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove402 v38984/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove414 v38856/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove429 v39075/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove444;v18334/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22433/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22312/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v24405/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27679/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28764/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32314/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 \
    v32835/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move315 v27605/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove337 v31694/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove358 v28428/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove376 v31726/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove389 v38815/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v38986/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38858/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v39077/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18324/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22411/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v22300\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    8 v24386/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove243 v27644/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove261 v28719/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove274 v32274/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove294 v32784/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove315 v27586/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31684/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v28402/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v31724/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v38811/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v38982/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v388\
    54/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    429 v39073/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove444;v18318/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove180 v22417/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove203 v22293/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove228 v24377/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove242 v27668/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28746/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32293/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v32805/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v27562/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31656/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v2\
    8375/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve376 v31705/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove387 v38800/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove401 v38979/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove414 v38843/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove428 v39070/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove444"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block091.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows024From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v03156 v03402;v08349 v08920 v10444 v10764;v08363 v08934 v10458 v1077\
    8;v09903 v13050 v12668 v13217;v09812 v13040 v12599 v13224;v09889 v13054 v12670 v13230;v09875 v\
    13040 v12663 v13224;v09868 v13046 v12656 v13211"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v03156/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove21 v03402/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove37;v08349/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v08920/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10444/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10764/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v08363/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v08934/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10458/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v1\
    0778/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve139;v09903/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove62 v13050/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove87 v12668/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove116 v13217/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove141;v09812/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove62 v13040/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12599/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13224/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09889/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13054/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v12670/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13230\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    1;v09875/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove62 v13040/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove86 v12663/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove115 v13224/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove142;v09868/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove62 v13046/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12656/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13211/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v17699 v17824 v19144 v19661 v19144 v19661 v21132 v21259 v32527 v325\
    62 v32712 v32790 v32712 v32790 v33936 v33987;v17701 v17826 v19146 v19663 v19156 v19674 v21135 \
    v21262 v32530 v32565 v32715 v32793 v32750 v32828 v33941 v33992;v18314 v22401 v22289 v24371 v27\
    652 v28728 v32285 v32796 v27577 v31661 v28392 v31710 v38801 v38960 v38844 v39051;v18299 v2239\
    7 v22272 v24366 v27646 v28721 v32278 v32788 v27566 v31675 v28379 v31717 v38804 v38963 v38847 v\
    39054;v18312 v22403 v22286 v24372 v27649 v28725 v32280 v32791 v27580 v31679 v28395 v31719 v388\
    06 v38965 v38849 v39056;v18309 v22397 v22283 v24366 v27636 v28710 v32266 v32775 v27575 v31675 \
    v28389 v31717 v38802 v38961 v38845 v39052;v18308 v22398 v22282 v24365 v27647 v28722 v32277 v32\
    787 v27557 v31653 v28369 v31702 v38799 v38958 v38842 v39049"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v17699/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove177 v17824/EN.Certificate.ReplayGluingRows.Block091.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v19144/EN.Certificate.ReplayGluing\
      Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19661/EN.Certificat\
      e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19144\
      /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move260 v19661/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove273 v21132/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove293 v21259/EN.Certificate.ReplayGluingRows.Block091.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v32527/EN.Certificate.ReplayGluingRows\
      .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v32562/EN.Certificate.Re\
      playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32712/EN.\
      Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      375 v32790/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove386 v32712/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove400 v32790/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v33936/EN.Certificate.ReplayGluingRows.Blo\
      ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v33987/EN.Certificate.Replay\
      GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v17701/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 \
      v17826/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove201 v19146/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove227 v19663/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove241 v19156/EN.Certificate.ReplayGluingRows.Block09\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19674/EN.Certificate.ReplayGlui\
      ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v21135/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v212\
      62/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove310 v32530/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove335 v32565/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove356 v32715/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v32793/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v32750/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v32828/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve413 v33941/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0003.maskMove426 v33992/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove442;v18314/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22401/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22289/EN.Certificate.Repl\
      ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v24371/EN.Ce\
      rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
      2 v27652/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      002.maskMove261 v28728/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove274 v32285/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove294 v32796/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v27577/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31661/EN.Certif\
      icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v2\
      8392/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove376 v31710/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove387 v38801/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0003.maskMove402 v38960/EN.Certificate.ReplayGluingRows.Block091.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38844/EN.Certificate.ReplayGluing\
      Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v39051/EN.Certificat\
      e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18299\
      /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move180 v22397/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove203 v22272/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove228 v24366/EN.Certificate.ReplayGluingRows.Block091.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27646/EN.Certificate.ReplayGluingRows\
      .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28721/EN.Certificate.Re\
      playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32278/EN.\
      Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      294 v32788/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove315 v27566/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove337 v31675/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28379/EN.Certificate.ReplayGluingRows.Blo\
      ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v31717/EN.Certificate.Replay\
      GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v38804/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 \
      v38963/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove414 v38847/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove429 v39054/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove444;v18312/EN.Certificate.ReplayGluingRows.Block09\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22403/EN.Certificate.ReplayGlui\
      ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22286/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v243\
      72/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove242 v27649/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove261 v28725/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove274 v32280/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v32791/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v27580/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31679/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
      ve358 v28395/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0002.maskMove376 v31719/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove389 v38806/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v38965/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38849/EN.Certificate.Repl\
      ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v39056/EN.Ce\
      rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
      4;v18309/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove180 v22397/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove204 v22283/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove228 v24366/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v27636/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28710/EN.Certif\
      icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v3\
      2266/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove294 v32775/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove315 v27575/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove337 v31675/EN.Certificate.ReplayGluingRows.Block091.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v28389/EN.Certificate.ReplayGluing\
      Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v31717/EN.Certificat\
      e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v38802\
      /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
      Move402 v38961/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0003.maskMove414 v38845/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove429 v39052/EN.Certificate.ReplayGluingRows.Block091.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18308/EN.Certificate.ReplayGluingRows\
      .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22398/EN.Certificate.Re\
      playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22282/EN.\
      Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      228 v24365/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove242 v27647/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove261 v28722/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32277/EN.Certificate.ReplayGluingRows.Blo\
      ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v32787/EN.Certificate.Replay\
      GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v27557/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 \
      v31653/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove358 v28369/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove376 v31702/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove387 v38799/EN.Certificate.ReplayGluingRows.Block09\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v38958/EN.Certificate.ReplayGlui\
      ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38842/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v390\
      49/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove444"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block091.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows024From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v17711 v17838 v19171 v19691 v19171 v19691 v21148 v21271 v32546 v32\
    581 v32765 v32843 v32765 v32843 v33969 v34020;v18332 v22421 v22310 v24394 v27673 v28752 v3230\
    9 v32823 v27590 v31663 v28407 v31712 v38820 v39013 v38863 v39104;v18302 v22407 v22275 v24383 v\
    27656 v28732 v32296 v32808 v27568 v31682 v28381 v31722 v38827 v39023 v38870 v39114;v18330 v224\
    23 v22307 v24395 v27670 v28749 v32304 v32818 v27593 v31690 v28410 v31729 v38829 v39025 v38872 \
    v39116;v18323 v22407 v22299 v24383 v27639 v28713 v32269 v32778 v27583 v31682 v28398 v31722 v38\
    824 v39018 v38867 v39109;v18317 v22414 v22292 v24375 v27663 v28740 v32288 v32799 v27559 v3165\
    5 v28371 v31704 v38804 v39000 v38847 v39091"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v17711/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove177 v17838/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove200 v19171/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19691/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19171/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19691/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v21148/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v21271/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v3\
    2546/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve334 v32581/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove355 v32765/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove375 v32843/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove386 v32765/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove400 v32843/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v33969/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v34020/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v18332/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22421/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22310/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v24394/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 \
    v27673/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move261 v28752/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove274 v32309/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove294 v32823/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove315 v27590/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove337 v31663/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28407/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v31712/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v38820/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v39013/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38863/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v39104\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    4;v18302/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove180 v22407/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove203 v22275/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove228 v24383/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove242 v27656/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove261 v28732/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32296/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v32808/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v27568/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31682/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28381/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v317\
    22/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    387 v38827/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove402 v39023/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove414 v38870/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove429 v39114/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove444;v18330/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove180 v22423/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22307/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v24395/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27670/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28749/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32304/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v3\
    2818/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve315 v27593/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove337 v31690/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove358 v28410/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove376 v31729/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove387 v38829/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v39025/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38872/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v39116/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18323/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22407/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v22299/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 \
    v24383/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move243 v27639/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove261 v28713/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove274 v32269/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove294 v32778/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove315 v27583/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31682/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v28398/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v31722/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v38824/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v39018/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38867\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    9 v39109/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove444;v18317/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove180 v22414/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove203 v22292/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove228 v24375/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove242 v27663/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28740/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32288/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v32799/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v27559/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31655/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v283\
    71/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    376 v31704/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove387 v38804/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove401 v39000/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove414 v38847/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove428 v39091/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove444"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19924 v23586 v27685 v32451 v27685 v32451 v38817 v40953 v23573 v4\
    3825 v32327 v43892 v32327 v43892 v38860 v44209;v19908 v23577 v27643 v32432 v27642 v32431 v3881\
    8 v40937 v23552 v43826 v32275 v43905 v32273 v43894 v38861 v44212;v19922 v23587 v27682 v32458 v\
    27677 v32452 v38822 v40951 v23569 v43827 v32320 v43907 v32313 v43895 v38865 v44215;v19919 v235\
    77 v27673 v32432 v27659 v32422 v38820 v40922 v23565 v43826 v32309 v43905 v32300 v43893 v38863 \
    v44211;v19914 v23583 v27652 v32440 v27666 v32445 v38801 v40932 v23559 v43821 v32285 v43877 v32\
    292 v43891 v38844 v44191"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19924/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove181 v23586/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove205 v27685/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v32451/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v27685/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v32451/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38817/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v40953/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v\
    23573/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove338 v43825/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove360 v32327/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove377 v43892/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove390 v32327/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove403 v43892/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v38860/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v44209/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445;v19908/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v23577/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v27643/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v32432/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    4 v27642/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove262 v32431/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove275 v38818/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove295 v40937/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove316 v23552/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove338 v43826/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v32275/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v43905/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v32273/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v43894/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v38861/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v442\
    12/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    445;v19922/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove183 v23587/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove207 v27682/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove229 v32458/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove244 v27677/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove262 v32452/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38822/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v40951/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v23569/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v43827/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v32320/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v4\
    3907/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve390 v32313/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove403 v43895/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove415 v38865/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove430 v44215/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove445;v19919/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v23577/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v27673/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v32432/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v27659/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v32422/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38820/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 \
    v40922/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move317 v23565/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove340 v43826/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove364 v32309/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove377 v43905/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove391 v32300/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v43893/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v38863/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v44211/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445;v19914/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v23583/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v27652\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    9 v32440/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove244 v27666/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove262 v32445/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove275 v38801/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove296 v40932/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove317 v23559/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v43821/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v32285/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v43877/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v32292/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v43891/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v388\
    44/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    431 v44191/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove446"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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

end EN.Certificate.ReplayGluingRows.Block091.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows024From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19904 v23574 v27635 v32427 v27635 v32427 v38823 v40933 v23547 v\
    43828 v32265 v43912 v32265 v43912 v38866 v44222;v19907 v23578 v27641 v32436 v27640 v32433 v388\
    25 v40936 v23550 v43830 v32271 v43916 v32270 v43914 v38868 v44224;v19906 v23575 v27639 v32428 \
    v27637 v32419 v38824 v40915 v23549 v43829 v32269 v43913 v32268 v43909 v38867 v44218;v19905 v23\
    576 v27636 v32429 v27638 v32430 v38802 v40925 v23548 v43822 v32266 v43879 v32267 v43900 v3884\
    5 v44194"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19904/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove181 v23574/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v27635/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v32427/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v27635/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v32427/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38823/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v40933/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 \
    v23547/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move338 v43828/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove360 v32265/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove377 v43912/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove390 v32265/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove403 v43912/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v38866/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v44222/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445;v19907/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v23578/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v27641/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v32436\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    4 v27640/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove262 v32433/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove275 v38825/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove296 v40936/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove317 v23550/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove340 v43830/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v32271/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v43916/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v32270/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v43914/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v38868/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v442\
    24/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    446;v19906/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove183 v23575/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove207 v27639/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove229 v32428/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove244 v27637/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove262 v32419/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38824/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v40915/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v23549/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v43829/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v32269/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v4\
    3913/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve390 v32268/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove403 v43909/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove415 v38867/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove431 v44218/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove446;v19905/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v23576/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v27636/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v32429/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v27638/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v32430/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38802/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 \
    v40925/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move317 v23548/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove339 v43822/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove361 v32266/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove377 v43879/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove390 v32267/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v43900/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v38845/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v44194/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19921 v23589 v27676 v32462 v27676 v32462 v38831 v40949 v23567 \
    v43833 v32311 v43919 v32311 v43919 v38874 v44228;v19918 v23579 v27670 v32434 v27658 v32426 v38\
    829 v40920 v23563 v43831 v32304 v43915 v32298 v43911 v38872 v44221;v19912 v23584 v27649 v3244\
    1 v27665 v32449 v38806 v40930 v23556 v43823 v32280 v43880 v32290 v43902 v38849 v44197"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19921/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove181 v23589/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v27676/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v32462/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v27676/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v32462/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38831/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v40949/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    7 v23567/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove338 v43833/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove360 v32311/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove377 v43919/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove390 v32311/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove403 v43919/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v38874/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v44228/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445;v19918/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v23579/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v27670/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v324\
    34/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    245 v27658/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove262 v32426/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove275 v38829/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove296 v40920/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove317 v23563/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove340 v43831/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v32304/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v43915/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v32298/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v43911/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v38872/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v4\
    4221/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve446;v19912/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove182 v23584/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove206 v27649/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove229 v32441/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove244 v27665/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v32449/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38806/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v40930/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v23556/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v43823/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v32280/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 \
    v43880/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move390 v32290/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove403 v43902/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove415 v38849/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove431 v44197/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove446"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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

end EN.Certificate.ReplayGluingRows.Block091.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows032From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19916 v23575 v27656 v32419 v27656 v32419 v38827 v40912 v2356\
    1 v43829 v32296 v43909 v32296 v43909 v38870 v44217;v19911 v23576 v27646 v32420 v27663 v32430 v\
    38804 v40914 v23555 v43822 v32278 v43878 v32288 v43900 v38847 v44193"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19916/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove181 v23575/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v27656/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v32419/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v27656/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v32419/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v38827/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v40912\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    7 v23561/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove338 v43829/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove365 v32296/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove377 v43909/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove391 v32296/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove403 v43909/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v38870/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v44217/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445;v19911/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v23576/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v27646/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v324\
    20/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    244 v27663/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove262 v32430/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove276 v38804/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove296 v40914/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove316 v23555/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove339 v43822/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v32278/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v43878/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v32288/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v43900/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v38847/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v4\
    4193/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve446"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19910 v23581 v27647 v32438 v27647 v32438 v38799 v40924 v2355\
    4 v43820 v32277 v43876 v32277 v43876 v38842 v44189"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v19910/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove181 v23581/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v27647/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v32438/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v27647/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v32438/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38799/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v4092\
    4/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    17 v23554/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove338 v43820/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove360 v32277/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove377 v43876/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove390 v32277/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove403 v43876/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v38842/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v44189/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445"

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
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 34) 33 (indexFromSlice (0 : Fin ((1 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row033From000Witnesses[(indexAfter (n := 34) 33 (indexFromSlice (0 : Fin ((1 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 34) 33 (indexFromSlice (0 : Fin ((1 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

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

end EN.Certificate.ReplayGluingRows.Block091.Rows032From000
end
end
end

/- ENReplay.Batches.GluingBlock091.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows000From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01430 v02260;v01388 v02181;v01351 v02128;v02526 v02738;v02539 v02751;v02539 v02675;v0269\
      6 v03000;v02751 v03076;v02607 v02903;v02751 v02979;v02530 v02741;v05471 v06375 v07588 v0\
      7775;v02546 v02757;v05428 v06277 v07581 v07768;v02546 v02678;v05428 v06235 v07577 v07762\
      \x3bv05454 v06312 v07581 v07768;v07570 v10359 v10366 v11108;v07577 v10319 v10319 v11102;\
      v07581 v10288 v10319 v11095;v02697 v03001;v08325 v08880 v10347 v10600;v02752 v03077;v082\
      67 v08754 v10326 v10607;v02608 v02904;v08308 v08859 v10340 v10593;v02752 v02982;v08267 v\
      08705 v10319 v10586;v08291 v08796 v10333 v10614;v09607 v12806 v12573 v12941;v09527 v1276\
      6 v12538 v12947;v09593 v12812 v12582 v12954;v09586 v12766 v12578 v12947;v09560 v12802 v1\
      2559 v12935"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01430/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove0 v02260/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove23;v01388/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove0 v02181/EN.Certificate.ReplayGluingRows.Block091.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23;v01351/EN.Certificate.ReplayGluingRows.\
      Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02128/EN.Certificate.Repla\
      yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24;v02526/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v0\
      2738/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove26;v02539/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove3 v02751/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove26;v02539/EN.Certificate.ReplayGluingRows.Block091.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7 v02675/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v02696/EN.Certificate.Repla\
      yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v03000/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v\
      02751/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove11 v03076/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove27;v02607/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove11 v02903/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02751/EN.Certificate.ReplayGluingRow\
      s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02979/EN.Certificate.Re\
      playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v02530/EN.C\
      ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      2 v02741/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove25;v05471/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove39 v06375/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove67 v07588/EN.Certificate.ReplayGluingRows.Block091\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v07775/EN.Certificate.ReplayGluing\
      Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121;v02546/EN.Certificat\
      e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02757/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve26;v05428/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove39 v06277/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove67 v07581/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove90 v07768/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121;v02546/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8 v02678/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v0542\
      8/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove40 v06235/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove67 v07577/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove88 v07762/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove121;v05454/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v06312/EN.Certificate.Repla\
      yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v07581/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v\
      07768/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove122;v07570/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove41 v10359/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove68 v10366/EN.Certificate.ReplayGluingRows.Block091.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v11108/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v07577/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v10319/EN\
      .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e68 v10319/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove92 v11102/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove123;v07581/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove41 v10288/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v10319/EN.Certificate.ReplayGlu\
      ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v11095/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v026\
      97/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove12 v03001/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove27;v08325/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove44 v08880/EN.Certificate.ReplayGluingRows.Block091.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10347/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10600/EN.Certificate.Repla\
      yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v02752/EN.Cer\
      tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 \
      v03077/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove27;v08267/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove43 v08754/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove70 v10326/EN.Certificate.ReplayGluingRows.Block091.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10607/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v02608/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02904/EN\
      .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e27;v08308/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove43 v08859/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove70 v10340/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove94 v10593/EN.Certificate.ReplayGluingRows.Block0\
      91.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v02752/EN.Certificate.ReplayGlu\
      ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02982/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v0826\
      7/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove44 v08705/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove70 v10319/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove94 v10586/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v08291/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v08796/EN.Certificate.Repla\
      yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10333/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v\
      10614/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove124;v09607/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove45 v12806/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove73 v12573/EN.Certificate.ReplayGluingRows.Block091.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v12941/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125;v09527/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v12766/EN\
      .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e71 v12538/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove97 v12947/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove125;v09593/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove45 v12812/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v12582/EN.Certificate.ReplayGlu\
      ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12954/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125;v095\
      86/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove46 v12766/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove72 v12578/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove97 v12947/EN.Certificate.ReplayGluingRows.Block091.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126;v09560/EN.Certificate.ReplayGluingRows.\
      Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v12802/EN.Certificate.Repl\
      ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v12559/EN.Cer\
      tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 \
      v12935/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove125"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
    3055;v02586 v02882;v02738 v03000;v02542 v02754;v05435 v06291 v07616 v07854;v02516 v02775;v0540\
    9 v06256 v07594 v07841;v02535 v02699;v05416 v06214 v07570 v07828;v05421 v06263 v07601 v07848;v\
    07581 v10326 v10333 v11236;v07564 v10307 v10307 v11230;v07570 v10281 v10314 v11209;v02676 v029\
    80;v08260 v08740 v10392 v10691;v02718 v03056;v08227 v08712 v10373 v10705;v02587 v02883;v08246 \
    v08733 v10387 v10670;v02739 v03003;v08234 v08663 v10359 v10642;v08239 v08719 v10380 v10712;v09\
    527 v12773 v12538 v12991;v09508 v12746 v12516 v13004;v09520 v12789 v12528 v13017;v09520 v1275\
    3 v12528 v13011;v09513 v12759 v12521 v12972"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01372/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
    kMove0 v02149/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove23;v01309/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove1 v02065/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove24;v02539/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove2 v02751/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove25;v02513/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove5 v02772/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v02526/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5 v02696/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v02675/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02979/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02717/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v03055/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;\
    v02586/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move11 v02882/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove27;v02738/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove11 v03000/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove28;v02542/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove4 v02754/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove25;v05435/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v06291/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v07616/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v07854/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121;v02516/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4 v02775/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove25;v05409/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v062\
    56/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    67 v07594/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove88 v07841/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove121;v02535/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove5 v02699/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove25;v05416/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove39 v06214/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v07570/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v07828/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121;v05421/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v06263/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v07601/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v07848/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121;v0758\
    1/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    2 v10326/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove68 v10333/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove92 v11236/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove123;v07564/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove42 v10307/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove68 v10307/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v11230/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v07570/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42 v10281/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v10314/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v11209/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v02676/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v0298\
    0/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2\
    7;v08260/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove43 v08740/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove70 v10392/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove94 v10691/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove124;v02718/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove11 v03056/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v08227/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v08712/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10373/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10705/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v02587/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02883/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v08246\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    3 v08733/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove70 v10387/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove95 v10670/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove124;v02739/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove11 v03003/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove28;v08234/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v08663/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10359/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10642/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v08239/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v08719/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10380/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10712\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    4;v09527/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove45 v12773/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove71 v12538/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove96 v12991/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove125;v09508/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove45 v12746/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v12516/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v13004/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125;v09520/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v12789/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v12528/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v13017/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125;v0952\
    0/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    6 v12753/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove71 v12528/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove97 v13011/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove125;v09513/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove46 v12759/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove71 v12521/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v12972/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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

end EN.Certificate.ReplayGluingRows.Block091.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows000From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01293 v02049;v02539 v02675;v02526 v02696;v02539 v02662;v02662 v02958;v02641 v03034;v02565 v\
    02861;v02675 v02958;v02540 v02681;v05485 v06389 v07616 v07815;v02527 v02702;v05442 v06284 v076\
    07 v07801;v02542 v02665;v05435 v06242 v07581 v07794;v05459 v06319 v07612 v07808;v07616 v10392 \
    v10406 v11189;v07588 v10347 v10347 v11183;v07616 v10300 v10333 v11176;v02663 v02959;v08320 v08\
    873 v10300 v10509;v02642 v03035;v08253 v08747 v10293 v10516;v02566 v02862;v08301 v08852 v1029\
    3 v10502;v02676 v02961;v08260 v08698 v10288 v10495;v08284 v08789 v10300 v10523;v09560 v12773 v\
    12559 v12901;v09513 v12780 v12521 v12908;v09541 v12789 v12549 v12922;v09553 v12785 v12559 v129\
    15;v09548 v12766 v12556 v12894"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01293/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove0 v02049/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove23;v02539/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove6 v02675/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove26;v02526/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove4 v02696/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove26;v02539/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02662/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v02662/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02958/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02641/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v03034/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v02565/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v028\
    61/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    27;v02675/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove11 v02958/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove28;v02540/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove6 v02681/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove26;v05485/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove39 v06389/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove67 v07616/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v07815/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121;v02527/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6 v02702/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove26;v05442/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove39 v06284/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v07607/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v\
    07801/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove121;v02542/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove9 v02665/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove25;v05435/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove40 v06242/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove67 v07581/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove88 v07794/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121;v05459/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40 v06319/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v07612/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v07808/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121;v07616/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41 v10392/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v1\
    0406/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve92 v11189/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove123;v07588/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove42 v10347/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove68 v10347/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove92 v11183/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove123;v07616/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42 v10300/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v10333/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v11176/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v02663/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02959/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v08320/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v0\
    8873/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve70 v10300/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove95 v10509/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove124;v02642/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove11 v03035/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove27;v08253/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove43 v08747/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10293/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10516/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v02566/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02862/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27;v08301/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v08852/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10\
    293/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e95 v10502/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove124;v02676/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove11 v02961/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove28;v08260/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove44 v08698/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove70 v10288/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10495/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v08284/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43 v08789/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v10300/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10523/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124;v09560/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v12\
    773/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e73 v12559/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove99 v12901/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove125;v09513/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove45 v12780/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove71 v12521/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove96 v12908/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove125;v09541/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v12789/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v12549/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v12922/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125;v09553/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45 v12785/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v12\
    559/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e96 v12915/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove125;v09548/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove45 v12766/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove73 v12556/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove97 v12894/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove125"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
    ";;;v01430 v02260;v01388 v02181;v01351 v02128;v02696 v03000;v02751 v03076;v02751 v02979;v0\
      2607 v02903;v01441 v02271;v04122 v04637 v05658 v06627;v01403 v02196;v04109 v04613 v0562\
      3 v06564;v01366 v02143;v04092 v04590 v05560 v06487;v04109 v04613 v05595 v06529;v04366 v0\
      6773 v06779 v09311;v04354 v06747 v06747 v09278;v04342 v06689 v06722 v09237;v02706 v03010\
      \x3bv05658 v06627 v09720 v10271;v02766 v03080;v05609 v06543 v09678 v10259;v02761 v02985;\
      v05672 v06641 v09725 v10264;v02614 v02913;v05532 v06452 v09652 v10240;v05637 v06578 v096\
      92 v10264;v07281 v10037 v12440 v12717;v07233 v09967 v12365 v12724;v07286 v10016 v12417 v\
      12728;v07233 v09841 v12365 v12632;v07263 v09932 v12401 v12696"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01430/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove13 v02260/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove29;v01388/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove13 v02181/EN.Certificate.ReplayGluingRows.Block091\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v01351/EN.Certificate.ReplayGluing\
      Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02128/EN.Certificate\
      .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v02696/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve18 v03000/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove33;v02751/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove17 v03076/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove33;v02751/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02979/EN.Certificate.ReplayGlu\
      ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02607/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v0290\
      3/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove33;v01441/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove13 v02271/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove29;v04122/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v04637/EN.Certificate.ReplayGluingRows.Bl\
      ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v05658/EN.Certificate.Replay\
      GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06627/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;\
      v01403/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove13 v02196/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove29;v04109/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove47 v04613/EN.Certificate.ReplayGluingRows.Block091.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v05623/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06564/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v01366/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve14 v02143/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove30;v04092/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove48 v04590/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove75 v05560/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06487/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v04109/EN.Certif\
      icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v04\
      613/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove76 v05595/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove100 v06529/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove127;v04366/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v06773/EN.Certificate.ReplayGluingRow\
      s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v06779/EN.Certificate.Re\
      playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v09311/EN.\
      Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      128;v04354/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove52 v06747/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove77 v06747/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove103 v09278/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v04342/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v06689/EN.Certifi\
      cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v067\
      22/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove103 v09237/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove128;v02706/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove18 v03010/EN.Certificate.ReplayGluingRows.Block091.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05658/EN.Certificate.ReplayGluingRows\
      .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06627/EN.Certificate.Rep\
      layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09720/EN.Ce\
      rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
      0 v10271/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove135;v02766/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove17 v03080/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove34;v05609/EN.Certificate.ReplayGluingRows.Block09\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06543/EN.Certificate.ReplayGluin\
      gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09678/EN.Certificat\
      e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10259\
      /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move134;v02761/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove18 v02985/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove34;v05672/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06641/EN.Certificate.ReplayGluingRows.Bl\
      ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09725/EN.Certificate.Replay\
      GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10264/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136;\
      v02614/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove18 v02913/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove33;v05532/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove56 v06452/EN.Certificate.ReplayGluingRows.Block091.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09652/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10240/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v05637/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve56 v06578/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove81 v09692/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove110 v10264/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v07281/EN.Certificate.ReplayGluingRows.Blo\
      ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v10037/EN.Certificate.ReplayG\
      luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12440/EN.Certif\
      icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v1\
      2717/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
      maskMove138;v07233/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove57 v09967/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove82 v12365/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12724/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v07286/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v10016/EN\
      .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e82 v12417/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove111 v12728/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove138;v07233/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09841/EN.Certificate.ReplayGluingRows.Bloc\
      k091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12365/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v12632/EN.Certif\
      icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v0\
      7263/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove58 v09932/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove82 v12401/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove112 v12696/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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

end EN.Certificate.ReplayGluingRows.Block091.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows000From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01372 v02149;v01309 v02065;v02675 v02979;v02717 v03055;v02738 v03000;v02586 v02882;v0140\
    3 v02196;v04109 v04613 v05637 v06578;v01383 v02160;v04098 v04596 v05616 v06550;v01324 v02080;v\
    04079 v04571 v05553 v06473;v04104 v04602 v05588 v06515;v04354 v06747 v06754 v09291;v04349 v067\
    41 v06741 v09272;v04330 v06675 v06716 v09230;v02685 v02989;v05595 v06529 v09692 v10264;v02732 \
    v03065;v05581 v06508 v09666 v10247;v02745 v03006;v05602 v06536 v09699 v10271;v02601 v02892;v05\
    504 v06417 v09631 v10233;v05588 v06515 v09673 v10254;v07233 v09974 v12365 v12728;v07215 v0994\
    6 v12335 v12710;v07240 v09960 v12353 v12717;v07221 v09820 v12348 v12607;v07226 v09911 v12341 v\
    12678"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01372/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove13 v02149/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove29;v01309/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove14 v02065/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove30;v02675/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove18 v02979/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v02717/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03055/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v02738/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03000/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02586/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02882/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v01403\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    4 v02196/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove30;v04109/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove48 v04613/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove75 v05637/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove100 v06578/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove127;v01383/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02160/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v04098/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v04596/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v05616/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06550/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v01324/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v020\
    80/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    30;v04079/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove48 v04571/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove75 v05553/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove100 v06473/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove127;v04104/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove47 v04602/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v05588/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06515/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v04354/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v06747/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v06754/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v09291/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v\
    04349/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove52 v06741/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove77 v06741/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove103 v09272/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove128;v04330/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove53 v06675/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove78 v06716/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v09230/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v02685/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02989/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05595/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06529/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09692/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    9 v10264/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove135;v02732/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove17 v03065/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove33;v05581/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove56 v06508/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove81 v09666/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10247/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132;v02745/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03006/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05602/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06536/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09699/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v102\
    71/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    136;v02601/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove17 v02892/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove33;v05504/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove56 v06417/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove81 v09631/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove110 v10233/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v05588/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06515/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09673/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10254/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v07233/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09974/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v1\
    2365/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve112 v12728/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove137;v07215/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove57 v09946/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove82 v12335/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove111 v12710/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove137;v07240/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09960/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12353/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12717/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v07221/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09820/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12348\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    1 v12607/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove137;v07226/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove58 v09911/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove82 v12341/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove112 v12678/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove137"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
    ";;;;;v01293 v02049;v02662 v02958;v02641 v03034;v02675 v02958;v02565 v02861;v01366 v02143;\
      v04092 v04590 v05532 v06452;v01324 v02080;v04079 v04571 v05511 v06424;v01304 v02060;v040\
      74 v04566 v05497 v06410;v04079 v04571 v05504 v06417;v04342 v06689 v06696 v09210;v04330 v\
      06675 v06675 v09191;v04324 v06662 v06668 v09184;v02669 v02968;v05560 v06487 v09652 v1024\
      0;v02656 v03044;v05546 v06466 v09624 v10226;v02690 v02964;v05567 v06494 v09659 v10240;v0\
      2580 v02871;v05497 v06410 v09619 v10221;v05553 v06473 v09631 v10233;v07263 v09897 v1240\
      1 v12664;v07226 v09869 v12341 v12657;v07269 v09883 v12383 v12664;v07226 v09806 v12341 v1\
      2593;v07252 v09862 v12378 v12650"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01293/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove13 v02049/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove29;v02662/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove17 v02958/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove33;v02641/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove17 v03034/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v02675/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02958/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02565/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02861/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v01366/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02143/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v0409\
    2/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    7 v04590/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove74 v05532/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove100 v06452/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove127;v01324/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove13 v02080/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove29;v04079/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v04571/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v05511/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06424/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v01304/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02060/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v04074/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v045\
    66/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    74 v05497/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove100 v06410/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove127;v04079/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove49 v04571/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove76 v05504/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove100 v06417/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v04342/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v06689/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v06696/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v09210/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v04330/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v06675/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v\
    06675/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove103 v09191/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove128;v04324/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove52 v06662/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove77 v06668/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove103 v09184/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove128;v02669/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02968/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05560/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06487/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09652/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10240/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132;v0265\
    6/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    7 v03044/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove33;v05546/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove56 v06466/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove81 v09624/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove109 v10226/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove132;v02690/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02964/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05567/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06494/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09659/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10240/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v02580/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v028\
    71/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    33;v05497/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove56 v06410/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove81 v09619/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove110 v10221/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove133;v05553/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove56 v06473/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09631/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10233/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132;v07263/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09897/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12401/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12664/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v\
    07226/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove57 v09869/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove82 v12341/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove111 v12657/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove137;v07269/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove57 v09883/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove82 v12383/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12664/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v07226/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09806/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12341/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v12593/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v0725\
    2/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    7 v09862/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove82 v12378/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove111 v12650/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove137"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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

end EN.Certificate.ReplayGluingRows.Block091.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows000From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03234 v03480;v03246 v03492;v03176 v03422;v03176 v03422;v02706 v03010;v05658 v06627 v076\
    72 v07975;v02685 v02989;v05595 v06529 v07665 v07968;v02669 v02968;v05560 v06487 v07661 v07962;\
    v05623 v06564 v07665 v07968;v07828 v10642 v10649 v11333;v07762 v10586 v10586 v11327;v07794 v10\
    495 v10544 v11320;v03237 v03483;v08472 v09082 v10572 v10865;v03249 v03495;v08411 v08995 v1055\
    1 v10844;v03179 v03425;v08458 v09068 v10565 v10858;v03182 v03428;v08385 v08963 v10544 v10837;v\
    08431 v09021 v10558 v10851;v10037 v13115 v12717 v13300;v09841 v13075 v12632 v13306;v10016 v131\
    21 v12728 v13313;v09967 v13075 v12724 v13306;v09932 v13111 v12696 v13294"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03234/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove19 v03480/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove35;v03246/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove19 v03492/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove35;v03176/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove20 v03422/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v03176/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03422/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v02706/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v03010/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05658/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06627/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v076\
    72/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    106 v07975/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove129;v02685/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove16 v02989/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove31;v05595/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove54 v06529/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove79 v07665/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v07968/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v02669/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02968/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05560/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06487/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v07661/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v0\
    7962/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve129;v05623/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove54 v06564/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove79 v07665/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove107 v07968/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove130;v07828/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove55 v10642/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10649/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11333/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v07762/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v10586/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10586/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11327\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    1;v07794/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove55 v10495/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove80 v10544/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove108 v11320/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove131;v03237/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove19 v03483/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08472/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v09082/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10572/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10865/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v03249/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03495/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v084\
    11/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    60 v08995/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove83 v10551/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove114 v10844/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove139;v03179/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove20 v03425/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove36;v08458/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v09068/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10565/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10858/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v03182/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03428/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v08385/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v08\
    963/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e84 v10544/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove114 v10837/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove139;v08431/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove60 v09021/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove83 v10558/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove114 v10851/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v10037/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13115/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v12717/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v13300/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09841/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13075/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 \
    v12632/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move115 v13306/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove141;v10016/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove62 v13121/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove87 v12728/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove116 v13313/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09967/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13075/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12724/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13306/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v09932/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13111/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v126\
    96/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    115 v13294/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove141"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
    ";;;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v02766 v03080;v05609 v06543 v07700 v08054;v02\
    732 v03065;v05581 v06508 v07678 v08041;v02656 v03044;v05546 v06466 v07654 v08028;v05588 v0651\
    5 v07685 v08048;v07768 v10607 v10614 v11461;v07749 v10579 v10579 v11455;v07755 v10488 v10537 v\
    11434;v03249 v03495;v08411 v08995 v10677 v10910;v03265 v03511;v08392 v08970 v10656 v10891;v032\
    00 v03446;v08404 v08988 v10670 v10905;v03203 v03449;v08350 v08921 v10628 v10877;v08398 v08976 \
    v10663 v10898;v09848 v13082 v12639 v13350;v09799 v13055 v12586 v13363;v09834 v13098 v12621 v13\
    376;v09820 v13062 v12607 v13370;v09813 v13068 v12600 v13331"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03262/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove19 v03508/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove35;v03197/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove20 v03443/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove36;v03197/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove22 v03443/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v02766/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03080/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05609/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06543/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v07700/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v08054/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v\
    02732/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove15 v03065/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove31;v05581/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove54 v06508/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove79 v07678/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove104 v08041/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove129;v02656/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v03044/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05546/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06466/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v07654/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v08028/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v05588/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 \
    v06515/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move79 v07685/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove104 v08048/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove129;v07768/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove55 v10607/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove80 v10614/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11461/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v07749/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v10579/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10579/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11455/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v07755/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v104\
    88/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    80 v10537/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove108 v11434/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove131;v03249/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove20 v03495/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove36;v08411/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove61 v08995/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10677/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10910/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v03265/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03511/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08392/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v08970/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10\
    656/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e114 v10891/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove139;v03200/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove20 v03446/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove36;v08404/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove61 v08988/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove84 v10670/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10905/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140;v03203/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03449/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v08350/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v08921/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10628/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v\
    10877/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove139;v08398/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove60 v08976/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove83 v10663/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove114 v10898/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove139;v09848/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13082/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12639/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13350/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09799/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13055/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12586/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v1336\
    3/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    41;v09834/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove62 v13098/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove85 v12621/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove115 v13376/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove141;v09820/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove62 v13062/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12607/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13370/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09813/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13068/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12600/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13331/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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

end EN.Certificate.ReplayGluingRows.Block091.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows008From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03163 v03409;v02761 v02985;v05672 v06641 v07700 v08015;v02745 v03006;v0\
    5602 v06536 v07691 v08001;v02690 v02964;v05567 v06494 v07665 v07994;v05630 v06571 v07696 v0800\
    8;v07854 v10691 v10698 v11414;v07775 v10600 v10600 v11408;v07815 v10509 v10558 v11401;v03179 v\
    03425;v08458 v09068 v10523 v10818;v03200 v03446;v08404 v08988 v10502 v10811;v03150 v03396;v084\
    52 v09062 v10516 v10811;v03166 v03412;v08378 v08956 v10495 v10806;v08424 v09014 v10509 v10818;\
    v10002 v13082 v12689 v13260;v09827 v13089 v12614 v13267;v09988 v13098 v12703 v13281;v09953 v13\
    094 v12696 v13274;v09918 v13075 v12685 v13253"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove19 v03393/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove35;v03163/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove19 v03409/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove35;v02761/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove16 v02985/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05672/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06641/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v07700/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v08015/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v02745/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v03006/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;\
    v05602/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move54 v06536/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove79 v07691/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove106 v08001/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove129;v02690/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove15 v02964/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove32;v05567/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06494/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v07665/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07994/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v05630/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06571/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v07696\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    6 v08008/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove129;v07854/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove55 v10691/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove80 v10698/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove108 v11414/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove131;v07775/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v10600/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10600/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11408/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v07815/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v10509/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10558/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v1\
    1401/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve131;v03179/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove19 v03425/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove35;v08458/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove60 v09068/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove83 v10523/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove114 v10818/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140;v03200/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03446/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08404/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v08988/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10502/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10811/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;\
    v03150/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move19 v03396/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove35;v08452/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove60 v09062/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove83 v10516/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove114 v10811/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove140;v03166/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03412/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08378/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v08956/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10495/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10806/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140;v08424\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    0 v09014/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove83 v10509/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove114 v10818/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove139;v10002/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove62 v13082/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove87 v12689/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v13260/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09827/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13089/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12614/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13267/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09988/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v1\
    3098/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve87 v12703/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove116 v13281/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove141;v09953/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove62 v13094/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove86 v12696/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove116 v13274/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09918/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13075/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v12685/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13253/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
    ";;;;;;;;;v03147 v03393;v02614 v02913;v05532 v06452 v07644 v07905;v02601 v02892;v05504 v06417 v\
    07637 v07898;v02580 v02871;v05497 v06410 v07631 v07892;v05511 v06424 v07637 v07898;v07736 v104\
    60 v10467 v11294;v07717 v10432 v10432 v11288;v07723 v10418 v10425 v11281;v03182 v03428;v08385 \
    v08963 v10467 v10787;v03203 v03449;v08350 v08921 v10446 v10766;v03166 v03412;v08378 v08956 v10\
    460 v10780;v03153 v03399;v08344 v08915 v10439 v10759;v08357 v08928 v10453 v10773;v09897 v1304\
    7 v12664 v13214;v09806 v13034 v12593 v13220;v09883 v13051 v12664 v13227;v09869 v13034 v12657 v\
    13220;v09862 v13041 v12650 v13208"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove21 v03393/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove37;v02614/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove16 v02913/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove31;v05532/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06452/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v07644/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v07905/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v02601/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02892/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05504/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06417\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7\
    9 v07637/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove104 v07898/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove129;v02580/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove15 v02871/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove31;v05497/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove54 v06410/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v07631/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v07892/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v05511/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v06424/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v07637/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v07898/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130;v0\
    7736/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve55 v10460/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove80 v10467/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove108 v11294/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove131;v07717/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove55 v10432/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove80 v10432/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11288/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v07723/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v10418/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v10425/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v11281/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v03182\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2\
    1 v03428/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove37;v08385/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove60 v08963/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove83 v10467/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove114 v10787/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove139;v03203/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v03449/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08350/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v08921/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10446/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10766/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v03166/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v034\
    12/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    36;v08378/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove60 v08956/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove83 v10460/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove114 v10780/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove139;v03153/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove21 v03399/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v08344/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v08915/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10439/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10759/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v08357/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v08928/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10\
    453/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e114 v10773/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove139;v09897/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove62 v13047/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove85 v12664/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove116 v13214/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove141;v09806/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13034/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12593/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13220/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09883/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13051/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12664/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    5 v13227/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove141;v09869/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove62 v13034/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove86 v12657/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove115 v13220/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove142;v09862/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13041/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12650/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13208/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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

end EN.Certificate.ReplayGluingRows.Block091.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows008From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v01445 v02275;v04126 v04641 v05664 v06633;v01408 v02201;v04115 v04619 v05629 v06570;\
    v01371 v02148;v04097 v04595 v05566 v06493;v04115 v04619 v05601 v06535;v04371 v06778 v06785 v09\
    317;v04359 v06753 v06753 v09283;v04348 v06695 v06728 v09243;v02710 v03014;v05664 v06633 v0972\
    4 v10275;v02771 v03083;v05615 v06549 v09684 v10263;v02765 v02988;v05678 v06647 v09731 v10268;v\
    02618 v02917;v05538 v06458 v09658 v10246;v05643 v06584 v09698 v10269;v07285 v10043 v12444 v127\
    21;v07239 v09973 v12371 v12727;v07291 v10022 v12422 v12732;v07239 v09847 v12371 v12638;v07268 \
    v09938 v12406 v12702"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;v01445/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove13 v02275/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove29;v04126/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove47 v04641/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove74 v05664/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06633/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v01408/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove13 v02201/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v04115/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v04619/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v05629/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v065\
    70/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    127;v01371/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove14 v02148/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove30;v04097/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove48 v04595/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove75 v05566/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove100 v06493/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v04115/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v04619/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v05601/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06535/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v04371/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v06778/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v0\
    6785/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve103 v09317/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove128;v04359/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove52 v06753/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove77 v06753/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove103 v09283/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove128;v04348/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v06695/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v06728/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v09243/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v02710/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03014/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05664\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    6 v06633/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove81 v09724/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove110 v10275/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove135;v02771/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove17 v03083/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove34;v05615/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06549/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09684/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10263/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v02765/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02988/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05678/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v066\
    47/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    81 v09731/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove109 v10268/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove136;v02618/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove18 v02917/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove33;v05538/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove56 v06458/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09658/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10246/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v05643/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06584/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09698/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10269/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v\
    07285/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove57 v10043/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove82 v12444/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove111 v12721/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove138;v07239/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove57 v09973/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove82 v12371/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12727/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v07291/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v10022/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12422/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12732/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v0723\
    9/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    9 v09847/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove82 v12371/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove113 v12638/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove137;v07268/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove58 v09938/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove82 v12406/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v12702/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;v16000 v16165 v16372 v16612 v16372 v16612 v18273 v18705 v16831 v21732 v18341 v\
      22324 v18341 v22324 v25723 v25955;v04115 v04619 v05643 v06584;v15998 v16161 v16367 v1660\
      3 v16369 v16605 v18269 v18698 v16828 v21725 v18331 v22309 v18332 v22310 v25715 v25943;v0\
      4097 v04595 v05538 v06458;v15995 v16157 v16357 v16591 v16353 v16586 v18259 v18686 v1682\
      5 v21721 v18320 v22296 v18314 v22289 v25703 v25929;v15998 v16161 v16362 v16597 v16369 v1\
      6605 v18266 v18694 v16819 v21714 v18305 v22279 v18327 v22304 v25711 v25938;v16074 v1663\
      5 v16636 v17888 v17191 v18779 v22387 v23063 v17194 v22393 v18789 v23072 v19286 v26365 v2\
      6377 v30626;v16072 v16631 v16631 v17883 v17188 v18774 v22383 v23052 v17188 v22383 v1877\
      4 v23052 v19282 v26359 v26359 v30614;v16069 v16621 v16626 v17876 v17171 v18744 v22363 v2\
      3018 v17184 v22372 v18761 v23037 v19272 v26325 v26335 v30596;v05664 v06633 v07676 v07979\
      \x3bv16372 v16612 v18273 v18705 v17161 v17386 v20196 v20454 v24591 v25231 v27599 v28422 \
      v24979 v25420 v29165 v29309;v05615 v06549 v07706 v08059;v16364 v16599 v18264 v18692 v171\
      54 v17374 v20192 v20459 v24587 v25222 v27594 v28411 v24970 v25425 v29195 v29339;v05678 v\
      06647 v07705 v08020;v16374 v16614 v18274 v18706 v17164 v17389 v20200 v20460 v24594 v2523\
      4 v27603 v28426 v24982 v25424 v29173 v29317;v05538 v06458 v07647 v07909;v16353 v16586 v1\
      8259 v18686 v17141 v17359 v20172 v20440 v24568 v25200 v27564 v28377 v24940 v25397 v2914\
      6 v29279;v16369 v16605 v18266 v18694 v17158 v17379 v20185 v20453 v24576 v25209 v27573 v2\
      8387 v24964 v25421 v29186 v29330;v16831 v18341 v21732 v22324 v19924 v20273 v23573 v2377\
      4 v24591 v27599 v25231 v28422 v27685 v29816 v32327 v33301;v16819 v18326 v21714 v22303 v1\
      9919 v20262 v23565 v23758 v24576 v27588 v25209 v28404 v27673 v29798 v32309 v33276;v1683\
      2 v18338 v21728 v22318 v19922 v20270 v23569 v23768 v24597 v27608 v25236 v28431 v27682 v2\
      9813 v32320 v33294;v16819 v18305 v21714 v22279 v19908 v20242 v23552 v23735 v24576 v2757\
      3 v25209 v28387 v27643 v29764 v32275 v33238;v16825 v18320 v21721 v22296 v19914 v20255 v2\
      3559 v23750 v24568 v27564 v25200 v28377 v27652 v29774 v32285 v33249"

/-- Consecutive entries of Row011From000Witnesses, part 0. -/
noncomputable def Row011From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;v16000/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove156 v16165/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove184 v16372/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v16612/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v16372/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v16612/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
      ve263 v18273/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0002.maskMove278 v18705/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0002.maskMove298 v16831/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21732/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v18341/EN.Certificate.Repl\
      ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v22324/EN.Ce\
      rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
      8 v18341/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      003.maskMove392 v22324/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
      askMoves.Part0003.maskMove404 v25723/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
      b657caa4c1b7.MaskMoves.Part0003.maskMove418 v25955/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433;v04115/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v04619/EN.Certifi\
      cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v05\
      643/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove143 v06584/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove150;v15998/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove156 v16161/EN.Certificate.ReplayGluingRows.Block091.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v16367/EN.Certificate.ReplayGluingR\
      ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v16603/EN.Certificate\
      .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v16369/\
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
      ove246 v16605/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0002.maskMove263 v18269/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0002.maskMove277 v18698/EN.Certificate.ReplayGluingRows.Block091.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v16828/EN.Certificate.ReplayGluingRows.\
      Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21725/EN.Certificate.Rep\
      layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v18331/EN.C\
      ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
      66 v22309/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0002.maskMove378 v18332/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0003.maskMove392 v22310/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0003.maskMove404 v25715/EN.Certificate.ReplayGluingRows.Bloc\
      k091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v25943/EN.Certificate.ReplayG\
      luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432;v04097/EN.Certi\
      ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v0\
      4595/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove102 v05538/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0001.maskMove143 v06458/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove150;v15995/EN.Certificate.ReplayGluingRows.Block091.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158 v16157/EN.Certificate.ReplayGluing\
      Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v16357/EN.Certificat\
      e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v16591\
      /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move230 v16353/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove246 v16586/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove263 v18259/EN.Certificate.ReplayGluingRows.Block091.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v18686/EN.Certificate.ReplayGluingRows\
      .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v16825/EN.Certificate.Re\
      playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v21721/EN.\
      Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      343 v18320/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove366 v22296/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove378 v18314/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v22289/EN.Certificate.ReplayGluingRows.Blo\
      ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v25703/EN.Certificate.Replay\
      GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v25929/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433;\
      v15998/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove159 v16161/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove187 v16362/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove211 v16597/EN.Certificate.ReplayGluingRows.Block09\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v16369/EN.Certificate.ReplayGlui\
      ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v16605/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v182\
      66/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove278 v18694/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove298 v16819/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove319 v21714/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v18305/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v22279/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v18327/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve392 v22304/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0003.maskMove404 v25711/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove418 v25938/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove433;v16074/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v16635/EN.Certificate.Repl\
      ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v16636/EN.Ce\
      rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
      3 v17888/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove232 v17191/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove248 v18779/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove265 v22387/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v23063/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v17194/EN.Certif\
      icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v2\
      2393/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove344 v18789/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove367 v23072/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove379 v19286/EN.Certificate.ReplayGluingRows.Block091.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26365/EN.Certificate.ReplayGluing\
      Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v26377/EN.Certificat\
      e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v30626\
      /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
      Move434;v16072/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove161 v16631/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove189 v16631/EN.Certificate.ReplayGluingRows.Block091.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v17883/EN.Certificate.ReplayGluingRows\
      .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v17188/EN.Certificate.Re\
      playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18774/EN.\
      Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      265 v22383/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove279 v23052/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove299 v17188/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v22383/EN.Certificate.ReplayGluingRows.Blo\
      ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v18774/EN.Certificate.Replay\
      GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v23052/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 \
      v19282/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove393 v26359/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove405 v26359/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove419 v30614/EN.Certificate.ReplayGluingRows.Block09\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434;v16069/EN.Certificate.ReplayGlui\
      ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v16621/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v166\
      26/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove213 v17876/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove232 v17171/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove248 v18744/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v22363/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v23018/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v17184/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
      ve322 v22372/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0002.maskMove345 v18761/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0002.maskMove367 v23037/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v19272/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26325/EN.Certificate.Repl\
      ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v26335/EN.Ce\
      rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
      9 v30596/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      003.maskMove434;v05664/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove63 v06633/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove117 v07676/EN.Certificate.ReplayGluingRows.Block0\
      91.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v07979/EN.Certificate.ReplayGlu\
      ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v16372/EN.Certifi\
      cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v16\
      612/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove194 v18273/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove218 v18705/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove236 v17161/EN.Certificate.ReplayGluingRows.Block091.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17386/EN.Certificate.ReplayGluingR\
      ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v20196/EN.Certificate\
      .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v20454/\
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
      ove304 v24591/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0002.maskMove325 v25231/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0002.maskMove349 v27599/EN.Certificate.ReplayGluingRows.Block091.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28422/EN.Certificate.ReplayGluingRows.\
      Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24979/EN.Certificate.Rep\
      layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25420/EN.C\
      ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
      09 v29165/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0003.maskMove422 v29309/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0003.maskMove437;v05615/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06549/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v07706/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08059/EN.Certif\
      icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v1\
      6364/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
      maskMove167 v16599/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0001.maskMove194 v18264/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove217 v18692/EN.Certificate.ReplayGluingRows.Block091.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17154/EN.Certificate.ReplayGluing\
      Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17374/EN.Certificat\
      e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v20192\
      /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move283 v20459/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove302 v24587/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove325 v25222/EN.Certificate.ReplayGluingRows.Block091.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v27594/EN.Certificate.ReplayGluingRows\
      .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28411/EN.Certificate.Re\
      playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24970/EN.\
      Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      395 v25425/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove408 v29195/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove422 v29339/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove437;v05678/EN.Certificate.ReplayGluingRows.Blo\
      ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06647/EN.Certificate.ReplayG\
      luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v07705/EN.Certi\
      ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v\
      08020/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
      .maskMove151"

/-- Consecutive entries of Row011From000Witnesses, part 1. -/
noncomputable def Row011From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16374/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0001.maskMove167 v16614/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove194 v18274/EN.Certificate.ReplayGluingRows.Block091\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v18706/EN.Certificate.ReplayGluin\
      gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17164/EN.Certifica\
      te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v1738\
      9/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mas\
      kMove267 v20200/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0002.maskMove283 v20460/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0002.maskMove304 v24594/EN.Certificate.ReplayGluingRows.Block091.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v25234/EN.Certificate.ReplayGluingRow\
      s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v27603/EN.Certificate.R\
      eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28426/EN\
      .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
      e382 v24982/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0003.maskMove395 v25424/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0003.maskMove409 v29173/EN.Certificate.ReplayGluingRows.Block091.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29317/EN.Certificate.ReplayGluingRows.Bl\
      ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437;v05538/EN.Certificate.Repla\
      yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06458/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 \
      v07647/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove146 v07909/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove151;v16353/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove167 v16586/EN.Certificate.ReplayGluingRows.Block09\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v18259/EN.Certificate.ReplayGlui\
      ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v18686/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v171\
      41/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove251 v17359/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove267 v20172/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove283 v20440/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v24568/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v25200/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v27564/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
      ve369 v28377/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0002.maskMove382 v24940/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove395 v25397/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v29146/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29279/EN.Certificate.Repl\
      ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437;v16369/EN.Ce\
      rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
      8 v16605/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove195 v18266/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove218 v18694/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove236 v17158/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17379/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v20185/EN.Certif\
      icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v2\
      0453/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove302 v24576/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove326 v25209/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove350 v27573/EN.Certificate.ReplayGluingRows.Block091.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28387/EN.Certificate.ReplayGluing\
      Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24964/EN.Certificat\
      e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25421\
      /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
      Move408 v29186/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0003.maskMove422 v29330/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove437;v16831/EN.Certificate.ReplayGluingRows.Block091.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v18341/EN.Certificate.ReplayGluingRows\
      .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v21732/EN.Certificate.Re\
      playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v22324/EN.\
      Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      239 v19924/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove254 v20273/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove270 v23573/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v23774/EN.Certificate.ReplayGluingRows.Blo\
      ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v24591/EN.Certificate.Replay\
      GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v27599/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 \
      v25231/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove371 v28422/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove384 v27685/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove398 v29816/EN.Certificate.ReplayGluingRows.Block09\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v32327/EN.Certificate.ReplayGlui\
      ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33301/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440;v168\
      19/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove170 v18326/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove197 v21714/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove221 v22303/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v19919/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v20262/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v23565/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
      ve286 v23758/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0002.maskMove307 v24576/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0002.maskMove329 v27588/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v25209/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v28404/EN.Certificate.Repl\
      ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27673/EN.Ce\
      rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
      8 v29798/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      003.maskMove411 v32309/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
      askMoves.Part0003.maskMove424 v33276/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
      b657caa4c1b7.MaskMoves.Part0003.maskMove440;v16832/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v18338/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v21728/EN.Certif\
      icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v2\
      2318/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
      maskMove239 v19922/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0001.maskMove254 v20270/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove270 v23569/EN.Certificate.ReplayGluingRows.Block091.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v23768/EN.Certificate.ReplayGluing\
      Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v24597/EN.Certificat\
      e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v27608\
      /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move352 v25236/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove371 v28431/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove384 v27682/EN.Certificate.ReplayGluingRows.Block091.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v29813/EN.Certificate.ReplayGluingRows\
      .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v32320/EN.Certificate.Re\
      playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33294/EN.\
      Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      440;v16819/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove172 v18305/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove197 v21714/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v22279/EN.Certificate.ReplayGluingRows.Blo\
      ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v19908/EN.Certificate.Replay\
      GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v20242/EN.Cert\
      ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 \
      v23552/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove286 v23735/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove307 v24576/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove330 v27573/EN.Certificate.ReplayGluingRows.Block09\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v25209/EN.Certificate.ReplayGlui\
      ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v28387/EN.Certific\
      ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v276\
      43/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove398 v29764/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0003.maskMove411 v32275/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove424 v33238/EN.Certificate.ReplayGluingRows.Block091.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440;v16825/EN.Certificate.ReplayGluingRo\
      ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171 v18320/EN.Certificate.\
      ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v21721/E\
      N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve222 v22296/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0001.maskMove239 v19914/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0001.maskMove255 v20255/EN.Certificate.ReplayGluingRows.Block091.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v23559/EN.Certificate.ReplayGluingRows.B\
      lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v23750/EN.Certificate.Repl\
      ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v24568/EN.Ce\
      rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
      9 v27564/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      002.maskMove352 v25200/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove371 v28377/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
      b657caa4c1b7.MaskMoves.Part0003.maskMove384 v27652/EN.Certificate.ReplayGluingRows.Block\
      091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v29774/EN.Certificate.ReplayGl\
      uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v32285/EN.Certif\
      icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v3\
      3249/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
      maskMove440"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block091.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block091 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block091



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block091.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block091.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block091.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block091.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block091.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block091.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block091.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block091.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block091
end
end
