/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows008From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01445 v02275;v04126 v04641 v05664 v06633;v01371 v02148;v04097 v04595 v05566 v0649\
    3;v04115 v04619 v05601 v06535;v02771 v03083;v05615 v06549 v09684 v10263;v02765 v02988;v05678 v\
    06647 v09731 v10268;v02710 v03014;v05664 v06633 v09724 v10275;v02618 v02917;v05538 v06458 v096\
    58 v10246;v05643 v06584 v09698 v10269;v07239 v12371 v09973 v12727;v07291 v12422 v10022 v12732;\
    v07285 v12444 v10043 v12721;v07268 v12406 v09938 v12702;v07239 v12371 v09847 v12638;v04359 v06\
    753 v06753 v09283;v04371 v06778 v06785 v09317;v04348 v06695 v06728 v09243"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01445/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove13 v02275/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove29;v04126/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove47 v04641/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove73 v05664/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06633/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v01371/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02148/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v04097/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v04595/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74 v05566/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v064\
    93/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    123;v04115/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove49 v04619/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove75 v05601/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove99 v06535/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove123;v02771/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove17 v03083/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05615/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06549/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09684/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v10263/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126;v02765/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02988/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05\
    678/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e51 v06647/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove77 v09731/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove104 v10268/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove128;v02710/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove18 v03014/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove34;v05664/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06633/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09724/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v10275/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130;v02618/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02917/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05538/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v0\
    6458/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve77 v09658/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove105 v10246/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove129;v05643/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove51 v06584/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove77 v09698/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove105 v10269/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126;v07239/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v12371/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09973/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12727/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v07291/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v12422\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    0 v10022/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove107 v12732/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove133;v07285/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove54 v12444/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove80 v10043/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove107 v12721/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v07268/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v12406/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09938/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12702/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v07239/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v12371/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v0\
    9847/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve107 v12638/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove134;v04359/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove62 v06753/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove85 v06753/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove115 v09283/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove137;v04371/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v06778/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06785/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v09317/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v04348/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06695/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v06728\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    5 v09243/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove137"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1 = true

theorem Row012From000Slice0Cell0 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell1 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell2 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell3 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell4 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell5 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell6 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell7 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell8 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell9 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell10 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell11 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell12 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell13 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell14 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell15 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0 : ∀ j : Fin (indexSliceWidth 22 (0 : Fin ((22 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row012From000Slice0Cell0
  · exact Row012From000Slice0Cell1
  · exact Row012From000Slice0Cell2
  · exact Row012From000Slice0Cell3
  · exact Row012From000Slice0Cell4
  · exact Row012From000Slice0Cell5
  · exact Row012From000Slice0Cell6
  · exact Row012From000Slice0Cell7
  · exact Row012From000Slice0Cell8
  · exact Row012From000Slice0Cell9
  · exact Row012From000Slice0Cell10
  · exact Row012From000Slice0Cell11
  · exact Row012From000Slice0Cell12
  · exact Row012From000Slice0Cell13
  · exact Row012From000Slice0Cell14
  · exact Row012From000Slice0Cell15

theorem Row012From000Slice1Cell0 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell1 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell2 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell3 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell4 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell5 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1 : ∀ j : Fin (indexSliceWidth 22 (1 : Fin ((22 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row012From000Slice1Cell0
  · exact Row012From000Slice1Cell1
  · exact Row012From000Slice1Cell2
  · exact Row012From000Slice1Cell3
  · exact Row012From000Slice1Cell4
  · exact Row012From000Slice1Cell5

theorem Row012From000Tail : ∀ j : Fin 22, Row012From000Claim (indexAfter (n := 34) 12 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row012From000Slice0
  · exact Row012From000Slice1

theorem Row012From000Check : ∀ j : Fin 34, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 34) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v16000 v16165 v16372 v16612 v16372 v16612 v18273 v18705 v16831 v21732 v1834\
      1 v22324 v18341 v22324 v25723 v25955;v04097 v04595 v05538 v06458;v15995 v16157 v16357 v1\
      6591 v16353 v16586 v18259 v18686 v16825 v21721 v18320 v22296 v18314 v22289 v25703 v25929\
      \x3bv15998 v16161 v16362 v16597 v16369 v16605 v18266 v18694 v16819 v21714 v18305 v22279 \
      v18327 v22304 v25711 v25938;v05615 v06549 v07706 v08059;v16364 v16599 v18264 v18692 v171\
      54 v17374 v20192 v20459 v24587 v25222 v27594 v28411 v24970 v25425 v29195 v29339;v05678 v\
      06647 v07705 v08020;v16374 v16614 v18274 v18706 v17164 v17389 v20200 v20460 v24594 v2523\
      4 v27603 v28426 v24982 v25424 v29173 v29317;v05664 v06633 v07676 v07979;v16372 v16612 v1\
      8273 v18705 v17161 v17386 v20196 v20454 v24591 v25231 v27599 v28422 v24979 v25420 v2916\
      5 v29309;v05538 v06458 v07647 v07909;v16353 v16586 v18259 v18686 v17141 v17359 v20172 v2\
      0440 v24568 v25200 v27564 v28377 v24940 v25397 v29146 v29279;v16369 v16605 v18266 v1869\
      4 v17158 v17379 v20185 v20453 v24576 v25209 v27573 v28387 v24964 v25421 v29186 v29330;v1\
      6819 v21714 v18326 v22303 v24576 v25209 v27588 v28404 v19919 v23565 v20262 v23758 v2767\
      3 v32309 v29798 v33276;v16832 v21728 v18338 v22318 v24597 v25236 v27608 v28431 v19922 v2\
      3569 v20270 v23768 v27682 v32320 v29813 v33294;v16831 v21732 v18341 v22324 v24591 v2523\
      1 v27599 v28422 v19924 v23573 v20273 v23774 v27685 v32327 v29816 v33301;v16825 v21721 v1\
      8320 v22296 v24568 v25200 v27564 v28377 v19914 v23559 v20255 v23750 v27652 v32285 v2977\
      4 v33249;v16819 v21714 v18305 v22279 v24576 v25209 v27573 v28387 v19908 v23552 v20242 v2\
      3735 v27643 v32275 v29764 v33238;v16072 v16631 v16631 v17883 v17188 v18774 v22383 v2305\
      2 v17188 v22383 v18774 v23052 v19282 v26359 v26359 v30614;v16074 v16635 v16636 v17888 v1\
      7191 v18779 v22387 v23063 v17194 v22393 v18789 v23072 v19286 v26365 v26377 v30626;v1606\
      9 v16621 v16626 v17876 v17171 v18744 v22363 v23018 v17184 v22372 v18761 v23037 v19272 v2\
      6325 v26335 v30596"

/-- Consecutive entries of Row013From000Witnesses, part 0. -/
noncomputable def Row013From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;v16000/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.\
    Part0001.maskMove149 v16165/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove176 v16372/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove202 v16612/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove218 v16372/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v16612/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18273/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v18705/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v16831/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v21732/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v\
    18341/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove353 v22324/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove366 v18341/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove379 v22324/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove391 v25723/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove405 v25955/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove419;v04097/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v04595/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v05538/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v06458/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145;v15995/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v16157/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 \
    v16357/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move202 v16591/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove218 v16353/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove233 v16586/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove248 v18259/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove263 v18686/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v16825/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v21721/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v18320/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v22296/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v18314/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v22289\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    1 v25703/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove405 v25929/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove419;v15998/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove152 v16161/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove179 v16362/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove202 v16597/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v16369/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v16605/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v18266/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v18694/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v16819/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v217\
    14/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    328 v18305/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove353 v22279/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove366 v18327/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove379 v22304/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove391 v25711/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove405 v25938/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419;v05615/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06549/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v07706/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v08059/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v16364/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v16\
    599/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e181 v18264/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove204 v18692/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove220 v17154/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove235 v17374/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove250 v20192/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove264 v20459/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v24587/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v25222/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v27594/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28411/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v24970/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v\
    25425/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove392 v29195/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove406 v29339/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove420;v05678/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove59 v06647/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove112 v07705/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v08020/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v16374/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v16614/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v18274/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v18706/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v17164/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 \
    v17389/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move250 v20200/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove264 v20460/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove282 v24594/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove304 v25234/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove330 v27603/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28426/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v24982/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v25424/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v29173/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29317/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;v05664\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    9 v06633/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove112 v07676/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove141 v07979/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove146;v16372/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove154 v16612/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove181 v18273/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v18705/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v17161/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17386/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v20196/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v20454/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v245\
    91/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    304 v25231/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove330 v27599/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove354 v28422/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove367 v24979/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove380 v25420/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove393 v29165/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29309/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;v05538/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06458/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v07647/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v07909/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v16\
    353/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e154 v16586/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove181 v18259/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove205 v18686/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove221 v17141/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove235 v17359/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove250 v20172/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v20440/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v24568/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v25200/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v27564/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28377/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v\
    24940/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove380 v25397/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove393 v29146/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove406 v29279/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove420;v16369/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove155 v16605/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v18266/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v18694/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v17158/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17379/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v20185/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v20453/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    1 v24576/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove305 v25209/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove331 v27573/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove354 v28387/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove367 v24964/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove380 v25421/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v29186/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29330/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;v16819/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v21714/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v18326/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v223\
    03/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    223 v24576/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove238 v25209/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove253 v27588/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove268 v28404/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove291 v19919/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove309 v23565/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20262/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v23758/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v27673/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32309/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v29798/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v3\
    3276/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve423"

/-- Consecutive entries of Row013From000Witnesses, part 1. -/
noncomputable def Row013From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16832/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove159 v21728/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove186 v18338/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove207 v22318/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove223 v24597/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v25236/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27608/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28431/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v19922/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23569/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20270/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 \
    v23768/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move369 v27682/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove382 v32320/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove395 v29813/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove409 v33294/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove423;v16831/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v21732/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v18341/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v22324/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v24591/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v25231/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27599\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    8 v28422/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove291 v19924/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove309 v23573/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove335 v20273/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove356 v23774/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove369 v27685/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32327/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v29816/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v33301/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423;v16825/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v21721/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187 v183\
    20/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    207 v22296/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove223 v24568/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove238 v25200/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove253 v27564/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove268 v28377/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove291 v19914/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v23559/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v20255/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v23750/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v27652/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32285/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v2\
    9774/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve409 v33249/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove423;v16819/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove161 v21714/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove188 v18305/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove207 v22279/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v24576/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v25209/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v27573/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28387/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v19908/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23552/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 \
    v20242/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move356 v23735/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove369 v27643/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove382 v32275/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove395 v29764/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove409 v33238/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove423;v16072/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v16631/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v16631/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v17883/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v17188/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v18774\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    7 v22383/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove273 v23052/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove297 v17188/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove319 v22383/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove345 v18774/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove361 v23052/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v19282/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26359/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v26359/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v30614/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427;v16074/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v166\
    35/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    193 v16636/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove211 v17888/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove227 v17191/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove242 v18779/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove257 v22387/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove273 v23063/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17194/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v22393/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v18789/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v23072/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v19286/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v2\
    6365/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve400 v26377/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove413 v30626/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove427;v16069/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove167 v16621/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove194 v16626/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v17876/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v17171/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v18744/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v22363/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v23018/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17184/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 \
    v22372/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move346 v18761/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove361 v23037/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove374 v19272/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove387 v26325/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove400 v26335/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v30596/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row013From000WitnessesChunk0 ++ Row013From000WitnessesChunk1

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1 = true

theorem Row013From000Slice0Cell0 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell1 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template31
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell2 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell3 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell4 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell5 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell6 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell7 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell8 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell9 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell10 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell11 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell12 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell13 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell14 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell15 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0 : ∀ j : Fin (indexSliceWidth 21 (0 : Fin ((21 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row013From000Slice0Cell0
  · exact Row013From000Slice0Cell1
  · exact Row013From000Slice0Cell2
  · exact Row013From000Slice0Cell3
  · exact Row013From000Slice0Cell4
  · exact Row013From000Slice0Cell5
  · exact Row013From000Slice0Cell6
  · exact Row013From000Slice0Cell7
  · exact Row013From000Slice0Cell8
  · exact Row013From000Slice0Cell9
  · exact Row013From000Slice0Cell10
  · exact Row013From000Slice0Cell11
  · exact Row013From000Slice0Cell12
  · exact Row013From000Slice0Cell13
  · exact Row013From000Slice0Cell14
  · exact Row013From000Slice0Cell15

theorem Row013From000Slice1Cell0 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell1 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell2 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell3 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell4 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1 : ∀ j : Fin (indexSliceWidth 21 (1 : Fin ((21 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row013From000Slice1Cell0
  · exact Row013From000Slice1Cell1
  · exact Row013From000Slice1Cell2
  · exact Row013From000Slice1Cell3
  · exact Row013From000Slice1Cell4

theorem Row013From000Tail : ∀ j : Fin 21, Row013From000Claim (indexAfter (n := 34) 13 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row013From000Slice0
  · exact Row013From000Slice1

theorem Row013From000Check : ∀ j : Fin 34, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 34) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block073.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows008From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01308 v02064;v04078 v04570 v05503 v06416;v04085 v04577 v05510 v06423;v02661 v03\
    048;v05552 v06472 v09630 v10232;v02695 v02967;v05573 v06500 v09665 v10245;v02673 v02972;v0556\
    6 v06493 v09658 v10246;v02585 v02875;v05503 v06416 v09623 v10225;v05559 v06479 v09637 v10239;v\
    07232 v12347 v09875 v12663;v07274 v12388 v09889 v12670;v07268 v12406 v09903 v12668;v07256 v123\
    82 v09868 v12656;v07232 v12347 v09812 v12599;v04335 v06681 v06681 v09196;v04348 v06695 v06702 \
    v09216;v04329 v06667 v06674 v09190"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01308/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove13 v02064/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove29;v04078/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove47 v04570/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove73 v05503/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06416/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v04085/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v04577/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v05510/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06423/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123;v02661/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v\
    03048/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove34;v05552/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove51 v06472/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove77 v09630/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove104 v10232/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove127;v02695/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove17 v02967/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05573/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06500/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09665/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v10245/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126;v02673/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02972/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;\
    v05566/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move51 v06493/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove77 v09658/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove104 v10246/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove127;v02585/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove17 v02875/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove34;v05503/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06416/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09623/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v10225/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129;v05559/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06479/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v09637\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    4 v10239/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove127;v07232/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove54 v12347/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove80 v09875/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove107 v12663/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove134;v07274/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v12388/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09889/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12670/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v07268/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v12406/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09903/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v1\
    2668/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve133;v07256/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove54 v12382/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove80 v09868/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove107 v12656/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove134;v07232/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove56 v12347/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v09812/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v12599/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134;v04335/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v06681/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06681/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v09196\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    7;v04348/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove62 v06695/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove85 v06702/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove115 v09216/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove137;v04329/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove62 v06667/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06674/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v09190/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1 = true

theorem Row014From000Slice0Cell0 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell1 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell2 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell3 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell4 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell5 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell6 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell7 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell8 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell9 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell10 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell11 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell12 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell13 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell14 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell15 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0 : ∀ j : Fin (indexSliceWidth 20 (0 : Fin ((20 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row014From000Slice0Cell0
  · exact Row014From000Slice0Cell1
  · exact Row014From000Slice0Cell2
  · exact Row014From000Slice0Cell3
  · exact Row014From000Slice0Cell4
  · exact Row014From000Slice0Cell5
  · exact Row014From000Slice0Cell6
  · exact Row014From000Slice0Cell7
  · exact Row014From000Slice0Cell8
  · exact Row014From000Slice0Cell9
  · exact Row014From000Slice0Cell10
  · exact Row014From000Slice0Cell11
  · exact Row014From000Slice0Cell12
  · exact Row014From000Slice0Cell13
  · exact Row014From000Slice0Cell14
  · exact Row014From000Slice0Cell15

theorem Row014From000Slice1Cell0 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell1 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell2 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell3 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1 : ∀ j : Fin (indexSliceWidth 20 (1 : Fin ((20 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row014From000Slice1Cell0
  · exact Row014From000Slice1Cell1
  · exact Row014From000Slice1Cell2
  · exact Row014From000Slice1Cell3

theorem Row014From000Tail : ∀ j : Fin 20, Row014From000Claim (indexAfter (n := 34) 14 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row014From000Slice0
  · exact Row014From000Slice1

theorem Row014From000Check : ∀ j : Fin 34, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 34) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v15992 v16153 v16348 v16580 v16348 v16580 v18253 v18679 v16822 v21716 v183\
      08 v22282 v18308 v22282 v25696 v25921;v15993 v16154 v16349 v16581 v16356 v16589 v18255 v\
      18681 v16817 v21709 v18299 v22272 v18316 v22291 v25698 v25923;v05552 v06472 v07660 v0803\
      3;v16355 v16588 v18254 v18680 v17143 v17361 v20176 v20443 v24579 v25211 v27576 v28390 v2\
      4952 v25410 v29178 v29322;v05573 v06500 v07671 v07999;v16358 v16592 v18260 v18687 v1714\
      6 v17365 v20178 v20446 v24581 v25214 v27578 v28393 v24955 v25413 v29168 v29312;v05566 v0\
      6493 v07664 v07966;v16357 v16591 v18259 v18686 v17145 v17364 v20177 v20445 v24580 v2521\
      3 v27577 v28392 v24954 v25412 v29160 v29304;v05503 v06416 v07636 v07896;v16348 v16580 v1\
      8253 v18679 v17136 v17353 v20167 v20437 v24564 v25194 v27557 v28369 v24933 v25394 v2914\
      1 v29274;v16356 v16589 v18255 v18681 v17144 v17362 v20175 v20442 v24572 v25202 v27566 v2\
      8379 v24951 v25409 v29176 v29320;v16817 v21709 v18309 v22283 v24572 v25202 v27575 v2838\
      9 v19911 v23555 v20246 v23739 v27663 v32288 v29777 v33252;v16826 v21718 v18312 v22286 v2\
      4583 v25215 v27580 v28395 v19912 v23556 v20248 v23741 v27665 v32290 v29780 v33255;v1682\
      5 v21721 v18314 v22289 v24580 v25213 v27577 v28392 v19914 v23559 v20250 v23744 v27666 v3\
      2292 v29781 v33257;v16822 v21716 v18308 v22282 v24564 v25194 v27557 v28369 v19910 v2355\
      4 v20245 v23738 v27647 v32277 v29766 v33240;v16817 v21709 v18299 v22272 v24572 v25202 v2\
      7566 v28379 v19905 v23548 v20237 v23729 v27638 v32267 v29756 v33229;v16067 v16619 v1661\
      9 v17869 v17181 v18749 v22368 v23024 v17181 v22368 v18749 v23024 v19276 v26347 v26347 v3\
      0599;v16069 v16621 v16622 v17872 v17182 v18750 v22369 v23026 v17184 v22372 v18754 v2303\
      0 v19277 v26348 v26351 v30601;v16066 v16617 v16618 v17868 v17168 v18737 v22358 v23011 v1\
      7180 v22366 v18747 v23022 v19268 v26319 v26329 v30587"

/-- Consecutive entries of Row015From000Witnesses, part 0. -/
noncomputable def Row015From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;v15992/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Move\
    s.Part0001.maskMove149 v16153/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove176 v16348/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove202 v16580/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v16348/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v16580/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18253/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v18679/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v16822/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v21716/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    7 v18308/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove353 v22282/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove366 v18308/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove379 v22282/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove391 v25696/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove405 v25921/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419;v15993/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152 v16154/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v16349/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v16581/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v16356/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v165\
    89/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    249 v18255/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove262 v18681/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove279 v16817/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove302 v21709/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove328 v18299/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove353 v22272/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v18316/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v22291/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v25698/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v25923/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418;v05552/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06\
    472/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e112 v07660/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove140 v08033/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove146;v16355/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove154 v16588/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove181 v18254/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove204 v18680/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v17143/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17361/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v20176/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v20443/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v24579/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v\
    25211/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove330 v27576/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove354 v28390/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove367 v24952/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove380 v25410/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove392 v29178/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29322/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;v05573/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06500/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v07671/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v07999/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v16358/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 \
    v16592/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move181 v18260/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove204 v18687/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove220 v17146/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove235 v17365/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove250 v20178/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v20446/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v24581/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v25214/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v27578/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28393/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v24955\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    0 v25413/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove392 v29168/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove406 v29312/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove420;v05566/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove59 v06493/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove112 v07664/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v07966/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v16357/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v16591/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v18259/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v18686/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v1714\
    5/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    35 v17364/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove250 v20177/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove264 v20445/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove281 v24580/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove304 v25213/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove330 v27577/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28392/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v24954/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v25412/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v29160/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29304/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;v05\
    503/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e59 v06416/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove112 v07636/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove140 v07896/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove146;v16348/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove154 v16580/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove181 v18253/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v18679/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v17136/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17353/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v20167/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v20437/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v2\
    4564/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve304 v25194/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove330 v27557/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove354 v28369/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove367 v24933/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove380 v25394/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v29141/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29274/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;v16356/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v16589/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v18255/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v18681/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 \
    v17144/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move235 v17362/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove250 v20175/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove264 v20442/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove281 v24572/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove305 v25202/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v27566/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28379/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v24951/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v25409/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v29176/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29320\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    0;v16817/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove159 v21709/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove186 v18309/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove207 v22283/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove223 v24572/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove238 v25202/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27575/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28389/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v19911/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23555/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20246/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v237\
    39/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    369 v27663/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove382 v32288/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove395 v29777/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove409 v33252/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove423;v16826/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove159 v21718/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v18312/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v22286/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v24583/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v25215/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27580/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v2\
    8395/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve291 v19912/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove309 v23556/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove335 v20248/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove356 v23741/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove369 v27665/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32290/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v29780/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v33255/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423"

/-- Consecutive entries of Row015From000Witnesses, part 1. -/
noncomputable def Row015From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16825/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v21721/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v18314/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 \
    v22289/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move223 v24580/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove238 v25213/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove253 v27577/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove268 v28392/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove291 v19914/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23559/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20250/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v23744/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v27666/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32292/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v29781\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    9 v33257/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove423;v16822/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove159 v21716/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove186 v18308/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove207 v22282/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove223 v24564/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v25194/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27557/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28369/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v19910/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23554/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v202\
    45/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    356 v23738/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove369 v27647/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove382 v32277/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove395 v29766/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove409 v33240/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove423;v16817/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v21709/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v18299/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v22272/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v24572/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v25202/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v2\
    7566/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve268 v28379/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove291 v19905/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove309 v23548/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove335 v20237/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove356 v23729/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v27638/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32267/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v29756/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v33229/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423;v16067/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v16619/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 \
    v16619/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move211 v17869/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove227 v17181/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove242 v18749/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove257 v22368/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove273 v23024/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17181/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v22368/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v18749/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v23024/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v19276/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26347\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    0 v26347/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove413 v30599/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove427;v16069/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove166 v16621/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove193 v16622/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove211 v17872/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v17182/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v18750/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v22369/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v23026/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17184/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v223\
    72/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    345 v18754/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove361 v23030/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove374 v19277/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove387 v26348/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove400 v26351/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove413 v30601/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427;v16066/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v16617/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v16618/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v17868/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v17168/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v1\
    8737/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve257 v22358/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove273 v23011/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove297 v17180/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove319 v22366/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove345 v18747/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v23022/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v19268/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26319/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v26329/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v30587/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row015From000WitnessesChunk0 ++ Row015From000WitnessesChunk1

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1 = true

theorem Row015From000Slice0Cell0 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell1 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell2 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell3 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell4 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell5 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell6 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell7 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell8 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell9 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell10 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell11 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell12 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell13 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell14 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell15 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0 : ∀ j : Fin (indexSliceWidth 19 (0 : Fin ((19 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row015From000Slice0Cell0
  · exact Row015From000Slice0Cell1
  · exact Row015From000Slice0Cell2
  · exact Row015From000Slice0Cell3
  · exact Row015From000Slice0Cell4
  · exact Row015From000Slice0Cell5
  · exact Row015From000Slice0Cell6
  · exact Row015From000Slice0Cell7
  · exact Row015From000Slice0Cell8
  · exact Row015From000Slice0Cell9
  · exact Row015From000Slice0Cell10
  · exact Row015From000Slice0Cell11
  · exact Row015From000Slice0Cell12
  · exact Row015From000Slice0Cell13
  · exact Row015From000Slice0Cell14
  · exact Row015From000Slice0Cell15

theorem Row015From000Slice1Cell0 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (1 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell1 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (1 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell2 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (1 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1 : ∀ j : Fin (indexSliceWidth 19 (1 : Fin ((19 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row015From000Slice1Cell0
  · exact Row015From000Slice1Cell1
  · exact Row015From000Slice1Cell2

theorem Row015From000Tail : ∀ j : Fin 19, Row015From000Claim (indexAfter (n := 34) 15 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row015From000Slice0
  · exact Row015From000Slice1

theorem Row015From000Check : ∀ j : Fin 34, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 34) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block073.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows016From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v15997 v16159 v16361 v16595 v16361 v16595 v18262 v18689 v16816 v21710 v18301 v\
    22274 v18301 v22274 v25706 v25932;v05594 v06521 v07690 v08052;v16361 v16595 v18263 v18690 v171\
    49 v17368 v20188 v20456 v24573 v25204 v27583 v28398 v24944 v25401 v29189 v29333;v05636 v06577 \
    v07699 v08013;v16368 v16604 v18270 v18699 v17153 v17373 v20191 v20458 v24575 v25207 v27585 v28\
    401 v24947 v25405 v29170 v29314;v05629 v06570 v07670 v07973;v16367 v16603 v18269 v18698 v1715\
    1 v17371 v20189 v20452 v24574 v25206 v27584 v28400 v24946 v25404 v29162 v29306;v05517 v06430 v\
    07643 v07903;v16350 v16582 v18256 v18682 v17137 v17354 v20169 v20439 v24563 v25193 v27558 v283\
    70 v24932 v25393 v29143 v29276;v16366 v16601 v18263 v18690 v17150 v17369 v20182 v20450 v24571 \
    v25203 v27567 v28380 v24943 v25400 v29183 v29327;v16818 v21711 v18323 v22299 v24573 v25204 v27\
    583 v28398 v19916 v23561 v20258 v23753 v27656 v32296 v29785 v33261;v16829 v21723 v18330 v2230\
    7 v24588 v25221 v27593 v28410 v19918 v23563 v20261 v23756 v27658 v32298 v29788 v33264;v16828 v\
    21725 v18332 v22310 v24585 v25219 v27590 v28407 v19919 v23565 v20263 v23759 v27659 v32300 v297\
    89 v33266;v16823 v21717 v18317 v22292 v24565 v25195 v27559 v28371 v19911 v23555 v20252 v23746 \
    v27646 v32278 v29767 v33241;v16818 v21711 v18302 v22275 v24573 v25204 v27568 v28381 v19906 v23\
    549 v20239 v23731 v27637 v32268 v29757 v33230;v16071 v16630 v16630 v17882 v17175 v18764 v2237\
    5 v23041 v17175 v22375 v18764 v23041 v19262 v26339 v26339 v30605;v16072 v16631 v16632 v17885 v\
    17176 v18765 v22376 v23043 v17177 v22378 v18769 v23047 v19263 v26340 v26343 v30607;v16067 v166\
    19 v16625 v17875 v17167 v18739 v22359 v23013 v17174 v22367 v18756 v23032 v19260 v26318 v26328 \
    v30588"

/-- Consecutive entries of Row016From000Witnesses, part 0. -/
noncomputable def Row016From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;v15997/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMov\
    es.Part0001.maskMove153 v16159/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove180 v16361/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove203 v16595/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v16361/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v16595/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v18262/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v18689/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v16816/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v21710\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    7 v18301/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove353 v22274/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove366 v18301/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove379 v22274/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove391 v25706/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove405 v25932/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419;v05594/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06521/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v07690/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v08052/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v16361/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v1659\
    5/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    81 v18263/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove204 v18690/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove220 v17149/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove235 v17368/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove250 v20188/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove264 v20456/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v24573/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v25204/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v27583/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28398/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v24944/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v25\
    401/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e392 v29189/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove406 v29333/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove420;v05636/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove59 v06577/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove112 v07699/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove141 v08013/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146;v16368/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v16604/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181 v18270/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v18699/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v17153/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v1\
    7373/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve251 v20191/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove265 v20458/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove282 v24575/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove304 v25207/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove330 v27585/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28401/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v24947/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v25405/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v29170/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29314/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;v05629/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v\
    06570/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove112 v07670/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove143 v07973/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove147;v16367/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove154 v16603/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove181 v18269/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v18698/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v17151/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v17371/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v20189/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v20452/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v24574/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    4 v25206/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove330 v27584/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove354 v28400/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove367 v24946/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove380 v25404/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove392 v29162/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29306/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;v05517/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v06430/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v07643/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v07903/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v1635\
    0/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    54 v16582/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove181 v18256/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove205 v18682/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove221 v17137/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove236 v17354/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove251 v20169/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v20439/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v24563/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v25193/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v27558/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v28370/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v24\
    932/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e380 v25393/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove392 v29143/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove406 v29276/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove420;v16366/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove154 v16601/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove181 v18263/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v18690/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v17150/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v17369/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v20182/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v20450/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v\
    24571/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove304 v25203/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove330 v27567/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove354 v28380/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove367 v24943/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove380 v25400/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v29183/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v29327/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420;v16818/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v21711/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v18323/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v22299/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    3 v24573/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove238 v25204/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove253 v27583/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove268 v28398/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove291 v19916/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove309 v23561/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v20258/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v23753/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v27656/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32296/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v29785/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v332\
    61/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    423;v16829/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove159 v21723/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove186 v18330/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove207 v22307/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove223 v24588/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove238 v25221/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27593/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28410/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v19918/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v23563/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v20261/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v2\
    3756/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve370 v27658/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove382 v32298/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove395 v29788/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove409 v33264/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove423;v16828/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v21725/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187 v18332/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v22310/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v24585/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v25219/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27590/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 \
    v28407/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move291 v19919/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove312 v23565/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove338 v20263/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove357 v23759/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove370 v27659/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32300/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v29789/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v33266/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423"

/-- Consecutive entries of Row016From000Witnesses, part 1. -/
noncomputable def Row016From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16823/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v21717/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187 v18317\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    7 v22292/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove223 v24565/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove238 v25195/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove253 v27559/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove268 v28371/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove291 v19911/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v23555/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v20252/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v23746/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v27646/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v32278/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v297\
    67/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    409 v33241/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove423;v16818/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove161 v21711/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove188 v18302/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove207 v22275/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove223 v24573/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v25204/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v27568/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v28381/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v19906/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v23549/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v2\
    0239/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve357 v23731/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove370 v27637/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove382 v32268/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove395 v29757/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove409 v33230/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove423;v16071/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v16630/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v16630/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v17882/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v17175/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v18764/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 \
    v22375/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move273 v23041/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove297 v17175/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove319 v22375/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove345 v18764/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove361 v23041/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v19262/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26339/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v26339/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v30605/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427;v16072/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v16631\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    5 v16632/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove212 v17885/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove228 v17176/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove242 v18765/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove257 v22376/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove273 v23043/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17177/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v22378/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v18769/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v23047/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v19263/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v263\
    40/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    400 v26343/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove413 v30607/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove427;v16067/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove168 v16619/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove195 v16625/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove212 v17875/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v17167/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v18739/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v22359/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v23013/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v17174/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v2\
    2367/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve346 v18756/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove361 v23032/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove374 v19260/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove387 v26318/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove400 v26328/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v30588/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row016From000WitnessesChunk0 ++ Row016From000WitnessesChunk1

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1 = true

theorem Row016From000Slice0Cell0 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell1 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell2 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell3 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell4 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell5 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell6 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell7 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell8 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell9 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell10 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell11 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell12 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell13 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell14 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell15 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0 : ∀ j : Fin (indexSliceWidth 18 (0 : Fin ((18 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row016From000Slice0Cell0
  · exact Row016From000Slice0Cell1
  · exact Row016From000Slice0Cell2
  · exact Row016From000Slice0Cell3
  · exact Row016From000Slice0Cell4
  · exact Row016From000Slice0Cell5
  · exact Row016From000Slice0Cell6
  · exact Row016From000Slice0Cell7
  · exact Row016From000Slice0Cell8
  · exact Row016From000Slice0Cell9
  · exact Row016From000Slice0Cell10
  · exact Row016From000Slice0Cell11
  · exact Row016From000Slice0Cell12
  · exact Row016From000Slice0Cell13
  · exact Row016From000Slice0Cell14
  · exact Row016From000Slice0Cell15

theorem Row016From000Slice1Cell0 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (1 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell1 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (1 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1 : ∀ j : Fin (indexSliceWidth 18 (1 : Fin ((18 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row016From000Slice1Cell0
  · exact Row016From000Slice1Cell1

theorem Row016From000Tail : ∀ j : Fin 18, Row016From000Claim (indexAfter (n := 34) 16 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row016From000Slice0
  · exact Row016From000Slice1

theorem Row016From000Check : ∀ j : Fin 34, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 34) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v03267 v03513;v08397 v08975 v10661 v10896;v03202 v03448;v08410 v08994 v10675 \
    v10908;v03251 v03497;v08417 v09001 v10682 v10915;v03206 v03452;v08356 v08927 v10633 v10882;v08\
    403 v08981 v10668 v10903;v09805 v12592 v13061 v13367;v09840 v12627 v13104 v13380;v09854 v1264\
    5 v13088 v13354;v09819 v12606 v13074 v13335;v09826 v12613 v13067 v13373;v07754 v10585 v10585 v\
    11459;v07774 v10613 v10620 v11466;v07761 v10494 v10543 v11439"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v03267/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove19 v03513/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove35;v08397/EN.Certificate.ReplayGluingRows.Block07\
      3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08975/EN.Certificate.ReplayGluin\
      gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10661/EN.Certificat\
      e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10896\
      /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move131;v03202/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove20 v03448/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove36;v08410/EN.Certificate.ReplayGluingRows.Block073.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v08994/EN.Certificate.ReplayGluingRows.Bl\
      ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10675/EN.Certificate.Replay\
      GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10908/EN.Cert\
      ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132;\
      v03251/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove20 v03497/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove36;v08417/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove53 v09001/EN.Certificate.ReplayGluingRows.Block073.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10682/EN.Certificate.ReplayGluingRo\
      ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10915/EN.Certificate.\
      ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v03206/E\
      N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve22 v03452/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove38;v08356/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove53 v08927/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove79 v10633/EN.Certificate.ReplayGluingRows.Block\
      073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10882/EN.Certificate.ReplayGl\
      uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v08403/EN.Certif\
      icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08\
      981/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove78 v10668/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove106 v10903/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove131;v09805/EN.Certificate.ReplayGluingRows.Block073.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12592/EN.Certificate.ReplayGluingRow\
      s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13061/EN.Certificate.Re\
      playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v13367/EN.\
      Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      135;v09840/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove57 v12627/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove83 v13104/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove108 v13380/EN.Certificate.ReplayGluingRows.Block\
      073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09854/EN.Certificate.ReplayGl\
      uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12645/EN.Certifi\
      cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v130\
      88/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove108 v13354/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove135;v09819/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove57 v12606/EN.Certificate.ReplayGluingRows.Block073.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13074/EN.Certificate.ReplayGluingRows\
      .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v13335/EN.Certificate.Re\
      playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09826/EN.\
      Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      57 v12613/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove83 v13067/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove108 v13373/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove135;v07754/EN.Certificate.ReplayGluingRows.Block\
      073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10585/EN.Certificate.ReplayGlu\
      ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10585/EN.Certific\
      ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v114\
      59/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove138;v07774/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove64 v10613/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove87 v10620/EN.Certificate.ReplayGluingRows.Block073.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v11466/EN.Certificate.ReplayGluingRows\
      .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v07761/EN.Certificate.Re\
      playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10494/EN.C\
      ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
      7 v10543/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove116 v11439/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove138"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1 = true

theorem Row017From000Slice0Cell0 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell1 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell2 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell3 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell4 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell5 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell6 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell7 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell8 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell9 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell10 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell11 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell12 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell13 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell14 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell15 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0 : ∀ j : Fin (indexSliceWidth 17 (0 : Fin ((17 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row017From000Slice0Cell0
  · exact Row017From000Slice0Cell1
  · exact Row017From000Slice0Cell2
  · exact Row017From000Slice0Cell3
  · exact Row017From000Slice0Cell4
  · exact Row017From000Slice0Cell5
  · exact Row017From000Slice0Cell6
  · exact Row017From000Slice0Cell7
  · exact Row017From000Slice0Cell8
  · exact Row017From000Slice0Cell9
  · exact Row017From000Slice0Cell10
  · exact Row017From000Slice0Cell11
  · exact Row017From000Slice0Cell12
  · exact Row017From000Slice0Cell13
  · exact Row017From000Slice0Cell14
  · exact Row017From000Slice0Cell15

theorem Row017From000Slice1Cell0 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (1 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (1 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (1 : Fin ((17 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (1 : Fin ((17 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1 : ∀ j : Fin (indexSliceWidth 17 (1 : Fin ((17 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice (1 : Fin ((17 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row017From000Slice1Cell0

theorem Row017From000Tail : ∀ j : Fin 17, Row017From000Claim (indexAfter (n := 34) 17 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row017From000Slice0
  · exact Row017From000Slice1

theorem Row017From000Check : ∀ j : Fin 34, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 34) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block073.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows016From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v17706 v17832 v19162 v19681 v19162 v19681 v21142 v21265 v32549 v32584 v3277\
    1 v32849 v32771 v32849 v33972 v34023;v08410 v08994 v10507 v10816;v17708 v17835 v19168 v19688 v\
    19165 v19685 v21144 v21267 v32538 v32573 v32757 v32835 v32736 v32814 v33960 v34011;v08417 v090\
    01 v10556 v10849;v17709 v17836 v19169 v19689 v19166 v19686 v21145 v21268 v32543 v32578 v32762 \
    v32840 v32744 v32822 v33966 v34017;v08356 v08927 v10451 v10771;v17700 v17825 v19154 v19672 v19\
    145 v19662 v21133 v21260 v32531 v32566 v32751 v32829 v32717 v32795 v33942 v33993;v17707 v1783\
    3 v19163 v19682 v19164 v19683 v21143 v21266 v32547 v32582 v32766 v32844 v32769 v32847 v33970 v\
    34021;v18298 v22271 v22404 v24381 v27565 v28378 v31680 v31720 v27654 v32295 v28730 v32807 v388\
    26 v38869 v39026 v39117;v18304 v22277 v22412 v24389 v27572 v28386 v31686 v31726 v27657 v32297 \
    v28734 v32810 v38828 v38871 v39028 v39119;v18306 v22280 v22409 v24388 v27569 v28383 v31662 v31\
    711 v27660 v32302 v28737 v32815 v38819 v38862 v39014 v39105;v18300 v22273 v22406 v24374 v2755\
    6 v28368 v31654 v31703 v27655 v32287 v28731 v32798 v38803 v38846 v39001 v39092;v18301 v22274 v\
    22405 v24382 v27567 v28380 v31681 v31721 v27637 v32268 v28711 v32777 v38824 v38867 v39019 v391\
    10;v17173 v18763 v18763 v19778 v24996 v27353 v28626 v29311 v24996 v28626 v27353 v29311 v35060 \
    v37358 v37358 v37594;v17177 v18768 v18769 v19783 v24999 v27356 v28630 v29316 v25001 v28632 v27\
    360 v29318 v35063 v37362 v37364 v37596;v17174 v18748 v18756 v19770 v24988 v27339 v28602 v2928\
    4 v24998 v28611 v27348 v29294 v35061 v37331 v37341 v37579"

/-- Consecutive entries of Row018From000Witnesses, part 0. -/
noncomputable def Row018From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v17706/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askM\
    oves.Part0001.maskMove156 v17832/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove183 v19162/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove206 v19681/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v19162/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19681/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v21142/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v21265/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v32549/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v325\
    84/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    332 v32771/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove355 v32849/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove368 v32771/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove381 v32849/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove394 v33972/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove408 v34023/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422;v08410/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v08994/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10507/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v10816/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v17708/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158 v17\
    835/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e185 v19168/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove206 v19688/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove222 v19165/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove237 v19685/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove252 v21144/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove267 v21267/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32538/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v32573/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v32757/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32835/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v32736/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v\
    32814/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove394 v33960/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove408 v34011/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove422;v08417/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove61 v09001/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove114 v10556/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v10849/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v17709/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158 v17836/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v19169/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v19689/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v19166/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 \
    v19686/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move252 v21145/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove267 v21268/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove286 v32543/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove308 v32578/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove334 v32762/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32840/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v32744/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32822/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v33966/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v34017/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422;v08356\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    1 v08927/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove114 v10451/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove144 v10771/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove148;v17700/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove158 v17825/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove185 v19154/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v19672/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v19145/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19662/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v21133/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v21260/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v325\
    31/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    308 v32566/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove334 v32751/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove355 v32829/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove368 v32717/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove381 v32795/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove394 v33942/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v33993/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422;v17707/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v17833/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184 v19163/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v19682/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v1\
    9164/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve237 v19683/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove252 v21143/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove267 v21266/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove286 v32547/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove307 v32582/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v32766/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32844/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v32769/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32847/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v33970/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v34021/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422;\
    v18298/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move162 v22271/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove189 v22404/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove208 v24381/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove224 v27565/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove240 v28378/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31680/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31720/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v27654/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32295/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28730/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32807\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    1 v38826/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove383 v38869/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove396 v39026/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove410 v39117/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove424;v18304/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove162 v22277/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22412/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v24389/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v27572/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28386/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31686/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v317\
    26/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    292 v27657/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove313 v32297/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove339 v28734/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove358 v32810/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove371 v38828/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove383 v38871/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v39028/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v39119/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424;v18306/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v22280/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22409/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v2\
    4388/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve224 v27569/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove240 v28383/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove255 v31662/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove269 v31711/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove292 v27660/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32302/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28737/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32815/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38819/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38862/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v39014/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 \
    v39105/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move424;v18300/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove162 v22273/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove189 v22406/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove208 v24374/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove224 v27556/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28368/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31654/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31703/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v27655/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32287/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28731\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove35\
    8 v32798/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove371 v38803/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove383 v38846/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove396 v39001/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove410 v39092/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove424;v18301/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v22274/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22405/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v24382/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v27567/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28380/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v316\
    81/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    269 v31721/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove292 v27637/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove313 v32268/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove339 v28711/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove358 v32777/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove371 v38824/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38867/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v39019/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v39110/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424"

/-- Consecutive entries of Row018From000Witnesses, part 1. -/
noncomputable def Row018From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v17173/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18763/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v1\
    8763/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve213 v19778/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove229 v24996/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove243 v27353/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove258 v28626/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove274 v29311/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v24996/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v28626/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v27353/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v29311/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v35060/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v37358/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 \
    v37358/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move414 v37594/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove428;v17177/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove169 v18768/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove196 v18769/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove213 v19783/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v24999/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v27356/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v28630/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v29316/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25001/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v28632\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    7 v27360/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove362 v29318/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove375 v35063/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove388 v37362/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove401 v37364/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove414 v37596/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428;v17174/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18748/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v18756/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19770/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v24988/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v273\
    39/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    258 v28602/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove274 v29284/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove298 v24998/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove321 v28611/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove347 v27348/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove362 v29294/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v35061/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v37331/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v37341/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37579/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row018From000WitnessesChunk0 ++ Row018From000WitnessesChunk1

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1 = true

theorem Row018From000Slice0Cell0 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell1 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell2 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell3 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell4 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell5 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell6 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell7 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell8 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell9 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell10 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell11 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell12 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell13 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell14 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell15 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0 : ∀ j : Fin (indexSliceWidth 16 (0 : Fin ((16 + 15) / 16))),
    Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row018From000Slice0Cell0
  · exact Row018From000Slice0Cell1
  · exact Row018From000Slice0Cell2
  · exact Row018From000Slice0Cell3
  · exact Row018From000Slice0Cell4
  · exact Row018From000Slice0Cell5
  · exact Row018From000Slice0Cell6
  · exact Row018From000Slice0Cell7
  · exact Row018From000Slice0Cell8
  · exact Row018From000Slice0Cell9
  · exact Row018From000Slice0Cell10
  · exact Row018From000Slice0Cell11
  · exact Row018From000Slice0Cell12
  · exact Row018From000Slice0Cell13
  · exact Row018From000Slice0Cell14
  · exact Row018From000Slice0Cell15

theorem Row018From000Tail : ∀ j : Fin 16, Row018From000Claim (indexAfter (n := 34) 18 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row018From000Slice0

theorem Row018From000Check : ∀ j : Fin 34, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 34) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v03152 v03398;v08457 v09067 v10521 v10815;v03181 v03427;v08464 v09074 v1052\
    8 v10822;v03168 v03414;v08384 v08962 v10500 v10809;v08430 v09020 v10514 v10823;v09833 v12620 v\
    13093 v13271;v09994 v12707 v13102 v13285;v10008 v12693 v13086 v13264;v09924 v12688 v13079 v132\
    57;v09959 v12700 v13097 v13278;v07780 v10606 v10606 v11412;v07860 v10697 v10704 v11419;v07821 \
    v10515 v10564 v11406"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v03152/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove19 v03398/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove35;v08457/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove52 v09067/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10521/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10815/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132;v03181/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03427/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08464/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v09074/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10\
    528/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e106 v10822/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove132;v03168/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove19 v03414/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove35;v08384/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove53 v08962/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove79 v10500/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10809/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132;v08430/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v09020/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10514/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10823/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v09833/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 \
    v12620/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move83 v13093/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove109 v13271/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove135;v09994/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove57 v12707/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove84 v13102/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove109 v13285/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v10008/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12693/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v13086/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v13264/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09924/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v126\
    88/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    84 v13079/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove109 v13257/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove135;v09959/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove57 v12700/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove84 v13097/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove109 v13278/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v07780/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10606/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10606/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v11412/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v07860/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10697/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v\
    10704/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove116 v11419/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove138;v07821/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove64 v10515/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove87 v10564/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove116 v11406/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove138"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1 = true

theorem Row019From000Slice0Cell0 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell1 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell2 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell3 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell4 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell5 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell6 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell7 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell8 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell9 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell10 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell11 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell12 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell13 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell14 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0 : ∀ j : Fin (indexSliceWidth 15 (0 : Fin ((15 + 15) / 16))),
    Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row019From000Slice0Cell0
  · exact Row019From000Slice0Cell1
  · exact Row019From000Slice0Cell2
  · exact Row019From000Slice0Cell3
  · exact Row019From000Slice0Cell4
  · exact Row019From000Slice0Cell5
  · exact Row019From000Slice0Cell6
  · exact Row019From000Slice0Cell7
  · exact Row019From000Slice0Cell8
  · exact Row019From000Slice0Cell9
  · exact Row019From000Slice0Cell10
  · exact Row019From000Slice0Cell11
  · exact Row019From000Slice0Cell12
  · exact Row019From000Slice0Cell13
  · exact Row019From000Slice0Cell14

theorem Row019From000Tail : ∀ j : Fin 15, Row019From000Claim (indexAfter (n := 34) 19 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row019From000Slice0

theorem Row019From000Check : ∀ j : Fin 34, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 34) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block073.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows016From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v17716 v17847 v19186 v19714 v19186 v19714 v21158 v21267 v32535 v32570 v327\
    32 v32810 v32732 v32810 v33956 v34007;v08464 v09074 v10570 v10863;v17717 v17848 v19187 v19715 \
    v19190 v19718 v21159 v21269 v32536 v32571 v32733 v32811 v32740 v32818 v33957 v34008;v08384 v08\
    962 v10465 v10785;v17704 v17830 v19157 v19676 v19151 v19669 v21139 v21263 v32528 v32563 v3273\
    1 v32809 v32713 v32791 v33938 v33989;v17712 v17840 v19172 v19693 v19181 v19703 v21152 v21269 v\
    32537 v32572 v32734 v32812 v32756 v32834 v33959 v34010;v18303 v22276 v22410 v24385 v27571 v283\
    85 v31683 v31723 v27661 v32301 v28738 v32814 v38813 v38856 v38984 v39075;v18334 v22312 v22433 \
    v24405 v27605 v28428 v31694 v31726 v27679 v32314 v28764 v32835 v38815 v38858 v38986 v39077;v18\
    336 v22315 v22429 v24404 v27597 v28420 v31664 v31713 v27688 v32329 v28773 v32850 v38810 v3885\
    3 v38981 v39072;v18318 v22293 v22417 v24377 v27562 v28375 v31656 v31705 v27668 v32293 v28746 v\
    32805 v38800 v38843 v38979 v39070;v18324 v22300 v22411 v24386 v27586 v28402 v31684 v31724 v276\
    44 v32274 v28719 v32784 v38811 v38854 v38982 v39073;v17178 v18767 v18767 v19782 v25003 v27359 \
    v28629 v29315 v25003 v28629 v27359 v29315 v35065 v37361 v37361 v37595;v17195 v18786 v18787 v19\
    799 v25012 v27368 v28645 v29338 v25014 v28647 v27372 v29340 v35082 v37380 v37382 v37597;v1718\
    5 v18752 v18760 v19775 v24995 v27345 v28605 v29288 v25007 v28614 v27351 v29298 v35073 v37334 v\
    37344 v37583"

/-- Consecutive entries of Row020From000Witnesses, part 0. -/
noncomputable def Row020From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v17716/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .Mas\
    kMoves.Part0001.maskMove156 v17847/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove183 v19186/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove206 v19714/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v19186/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19714/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v21158/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v21267/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v32535/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v3\
    2570/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve332 v32732/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove355 v32810/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove368 v32732/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove381 v32810/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove394 v33956/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v34007/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422;v08464/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v09074/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10570/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v10863/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v17717/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v\
    17848/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove183 v19187/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove206 v19715/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove222 v19190/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove237 v19718/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove252 v21159/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v21269/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v32536/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v32571/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v32733/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32811/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v32740/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    1 v32818/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove394 v33957/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove407 v34008/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove421;v08384/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove61 v08962/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove114 v10465/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v10785/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v17704/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158 v17830/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v19157/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v19676/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v1915\
    1/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    37 v19669/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove252 v21139/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove267 v21263/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove288 v32528/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove308 v32563/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove334 v32731/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32809/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v32713/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32791/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v33938/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v33989/EN.C\
    ertificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422;v17\
    712/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e157 v17840/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove184 v19172/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove206 v19693/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove222 v19181/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove237 v19703/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove252 v21152/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v21269/EN.Certificate.ReplayGluingRows.Bl\
    ock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v32537/EN.Certificate.ReplayGluin\
    gRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32572/EN.Certificate.Rep\
    layGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v32734/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32812/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v\
    32756/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove381 v32834/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove394 v33959/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove407 v34010/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove421;v18303/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove162 v22276/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22410/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v24385/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v27571/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28385/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31683/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31723/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    3 v27661/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove313 v32301/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove339 v28738/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove358 v32814/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove371 v38813/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove384 v38856/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38984/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v39075/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424;v18334/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v22312/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22433/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v244\
    05/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    224 v27605/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove240 v28428/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove255 v31694/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove269 v31726/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove293 v27679/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove313 v32314/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28764/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32835/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38815/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v38858/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38986/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v3\
    9077/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve424;v18336/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove162 v22315/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove189 v22429/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove208 v24404/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove224 v27597/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28420/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31664/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31713/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v27688/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32329/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28773/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 \
    v32850/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move371 v38810/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove384 v38853/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove397 v38981/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove410 v39072/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove424;v18318/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v22293/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22417/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v24377/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v27562/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28375/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31656\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    9 v31705/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove292 v27668/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove313 v32293/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove339 v28746/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove358 v32805/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove371 v38800/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38843/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v38979/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v39070/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424;v18324/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v22300/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v224\
    11/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    209 v24386/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove225 v27586/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove240 v28402/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove255 v31684/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove270 v31724/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove293 v27644/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32274/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28719/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32784/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38811/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v38854/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v3\
    8982/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve410 v39073/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove424;v17178/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove169 v18767/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove196 v18767/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove213 v19782/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v25003/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v27359/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v28629/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v29315/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25003/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v28629/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 \
    v27359/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move362 v29315/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove375 v35065/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove388 v37361/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove401 v37361/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove414 v37595/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove429"

/-- Consecutive entries of Row020From000Witnesses, part 1. -/
noncomputable def Row020From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v17195/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18786/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v18787/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19799/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v25012/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v27368\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove25\
    8 v28645/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove274 v29338/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove298 v25014/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove322 v28647/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove347 v27372/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove363 v29340/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v35082/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v37380/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v37382/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37597/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429;v17185/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v187\
    52/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    196 v18760/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove213 v19775/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove229 v24995/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove243 v27345/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove258 v28605/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove274 v29288/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25007/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v28614/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v27351/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v29298/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v35073/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v3\
    7334/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve401 v37344/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove414 v37583/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove428"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row020From000WitnessesChunk0 ++ Row020From000WitnessesChunk1

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1 = true

theorem Row020From000Slice0Cell0 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell1 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell2 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell3 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell4 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell5 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell6 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell7 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell8 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell9 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell10 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell11 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell12 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell13 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0 : ∀ j : Fin (indexSliceWidth 14 (0 : Fin ((14 + 15) / 16))),
    Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row020From000Slice0Cell0
  · exact Row020From000Slice0Cell1
  · exact Row020From000Slice0Cell2
  · exact Row020From000Slice0Cell3
  · exact Row020From000Slice0Cell4
  · exact Row020From000Slice0Cell5
  · exact Row020From000Slice0Cell6
  · exact Row020From000Slice0Cell7
  · exact Row020From000Slice0Cell8
  · exact Row020From000Slice0Cell9
  · exact Row020From000Slice0Cell10
  · exact Row020From000Slice0Cell11
  · exact Row020From000Slice0Cell12
  · exact Row020From000Slice0Cell13

theorem Row020From000Tail : ∀ j : Fin 14, Row020From000Claim (indexAfter (n := 34) 20 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row020From000Slice0

theorem Row020From000Check : ∀ j : Fin 34, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 34) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v03239 v03485;v08477 v09087 v10577 v10870;v03185 v03431;v08391 v0896\
      9 v10549 v10842;v08437 v09027 v10563 v10856;v09847 v12638 v13081 v13310;v10022 v12732 v1\
      3124 v13316;v10043 v12721 v13118 v13303;v09938 v12702 v13114 v13297;v09973 v12727 v1308\
      1 v13310;v07767 v10592 v10592 v11331;v07834 v10648 v10655 v11338;v07800 v10501 v10550 v1\
      1325"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v03239/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove19 v03485/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove35;v08477/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove52 v09087/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10577/EN.Certificate.ReplayGluingRows.Block0\
    73.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10870/EN.Certificate.ReplayGluingRow\
    s.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v03185/EN.Certificate.ReplayG\
    luingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03431/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v08391/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v08969/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v\
    10549/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove106 v10842/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove131;v08437/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove52 v09027/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove78 v10563/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove106 v10856/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove131;v09847/EN.Certificate.ReplayGluingRows.Block073.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12638/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13081/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v13310/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v10022/EN.Certifica\
    te.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12732/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v1312\
    4/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    09 v13316/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove135;v10043/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove57 v12721/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove84 v13118/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove109 v13303/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove135;v09938/EN.Certificate.ReplayGluingRows.Block073.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12702/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13114/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v13297/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09973/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12727/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v13081/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v\
    13310/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove136;v07767/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove64 v10592/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove87 v10592/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove116 v11331/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove138;v07834/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10648/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10655/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v11338/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v07800/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10501/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10550/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v1132\
    5/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    38"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1 = true

theorem Row021From000Slice0Cell0 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell1 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell2 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell3 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell4 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell5 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell6 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell7 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell8 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell9 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell10 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell11 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell12 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0 : ∀ j : Fin (indexSliceWidth 13 (0 : Fin ((13 + 15) / 16))),
    Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row021From000Slice0Cell0
  · exact Row021From000Slice0Cell1
  · exact Row021From000Slice0Cell2
  · exact Row021From000Slice0Cell3
  · exact Row021From000Slice0Cell4
  · exact Row021From000Slice0Cell5
  · exact Row021From000Slice0Cell6
  · exact Row021From000Slice0Cell7
  · exact Row021From000Slice0Cell8
  · exact Row021From000Slice0Cell9
  · exact Row021From000Slice0Cell10
  · exact Row021From000Slice0Cell11
  · exact Row021From000Slice0Cell12

theorem Row021From000Tail : ∀ j : Fin 13, Row021From000Claim (indexAfter (n := 34) 21 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row021From000Slice0

theorem Row021From000Check : ∀ j : Fin 34, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 34) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block073.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block073.Rows016From000

open EN.Certificate.ReplayGluingRows.Block073
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v17719 v17850 v19191 v19719 v19191 v19719 v21163 v21274 v32541 v32576 v3\
    2741 v32819 v32741 v32819 v33963 v34014;v08391 v08969 v10472 v10792;v17705 v17831 v19158 v1967\
    7 v19152 v19670 v21140 v21264 v32529 v32564 v32739 v32817 v32714 v32792 v33939 v33990;v17713 v\
    17841 v19173 v19694 v19182 v19704 v21153 v21273 v32542 v32577 v32742 v32820 v32761 v32839 v339\
    65 v34016;v18305 v22279 v22408 v24387 v27573 v28387 v31685 v31725 v27659 v32300 v28736 v32813 \
    v38820 v38863 v38993 v39084;v18338 v22318 v22427 v24408 v27608 v28431 v31696 v31729 v27677 v32\
    313 v28762 v32834 v38822 v38865 v38995 v39086;v18341 v22324 v22425 v24407 v27599 v28422 v3166\
    5 v31714 v27685 v32327 v28770 v32848 v38817 v38860 v38990 v39081;v18320 v22296 v22415 v24378 v\
    27564 v28377 v31657 v31706 v27666 v32292 v28744 v32804 v38801 v38844 v38988 v39079;v18326 v223\
    03 v22408 v24387 v27588 v28404 v31685 v31725 v27642 v32273 v28717 v32783 v38818 v38861 v38991 \
    v39082;v17176 v18765 v18765 v19780 v25000 v27358 v28627 v29313 v25000 v28627 v27358 v29313 v35\
    062 v37360 v37360 v37591;v17191 v18779 v18780 v19792 v25009 v27367 v28636 v29329 v25010 v2863\
    8 v27369 v29331 v35075 v37375 v37377 v37593;v17182 v18750 v18758 v19772 v24992 v27344 v28603 v\
    29286 v25005 v28612 v27350 v29296 v35068 v37333 v37343 v37582"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v17719/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove156 v17850/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove183 v19191/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v19719/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v19191/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19719/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v21163/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v21274/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32541/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 \
    v32576/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move332 v32741/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove355 v32819/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove368 v32741/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove381 v32819/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove394 v33963/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v34014/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422;v08391/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v08969/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10472/EN.Certificate.R\
    eplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v10792/EN.Certi\
    ficate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148;v17705/\
    EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    8 v17831/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove185 v19158/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove206 v19677/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove222 v19152/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove237 v19670/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove252 v21140/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v21264/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v32529/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v32564/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v32739/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32817/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v327\
    14/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    381 v32792/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove394 v33939/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove408 v33990/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove422;v17713/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove157 v17841/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove184 v19173/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v19694/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v19182/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v19704/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v21153/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v21273/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v3\
    2542/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve307 v32577/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove333 v32742/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove355 v32820/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove368 v32761/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove381 v32839/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v33965/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v34016/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421;v18305/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v22279/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22408/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v24387/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 \
    v27573/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move240 v28387/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove255 v31685/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove269 v31725/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove292 v27659/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove313 v32300/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28736/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32813/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38820/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v38863/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38993/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v39084\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    4;v18338/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove162 v22318/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove189 v22427/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove208 v24408/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove224 v27608/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove240 v28431/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31696/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v31729/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v27677/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32313/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28762/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v328\
    34/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    371 v38822/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove384 v38865/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove397 v38995/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove410 v39086/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove424;v18341/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove162 v22324/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22425/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v24407/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v27599/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28422/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31665/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v3\
    1714/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve292 v27685/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove313 v32327/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove339 v28770/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove358 v32848/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove371 v38817/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v38860/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38990/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v39081/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424;v18320/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v22296/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22415/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 \
    v24378/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move224 v27564/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove240 v28377/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove255 v31657/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove269 v31706/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove292 v27666/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32292/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v28744/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v32804/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38801/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38844/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v38988\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    0 v39079/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove424;v18326/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove162 v22303/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove189 v22408/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove209 v24387/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove225 v27588/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v28404/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v31685/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v31725/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v27642/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32273/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v287\
    17/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    358 v32783/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove371 v38818/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove384 v38861/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove397 v38991/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove410 v39082/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove424;v17176/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18765/EN.Certificate.ReplayGluingRows.Blo\
    ck073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v18765/EN.Certificate.ReplayGluing\
    Rows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19780/EN.Certificate.Repl\
    ayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v25000/EN.Certific\
    ate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v27358/EN.\
    Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v2\
    8627/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve274 v29313/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove298 v25000/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove321 v28627/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove347 v27358/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove362 v29313/EN.Certificate.ReplayGluingRows.Block073.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v35062/EN.Certificate.ReplayGluingRows.Block073.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v37360/EN.Certificate.ReplayGluingRows.B\
    lock073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v37360/EN.Certificate.ReplayGlui\
    ngRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v37591/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429;v17191/EN.Certif\
    icate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18779/E\
    N.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 \
    v18780/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move213 v19792/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove229 v25009/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove244 v27367/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove259 v28636/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove274 v29329/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25010/EN.Certificate.ReplayGluingRows.Block07\
    3.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v28638/EN.Certificate.ReplayGluingRows\
    .Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v27369/EN.Certificate.ReplayGl\
    uingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove363 v29331/EN.Certificate.\
    ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v35075/EN.Cert\
    ificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v37375\
    /EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    1 v37377/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove414 v37593/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove429;v17182/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove169 v18750/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove196 v18758/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove213 v19772/EN.Certificate.ReplayGluingRows.Block073.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v24992/EN.Certificate.ReplayGluingRows.Block\
    073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v27344/EN.Certificate.ReplayGluingRo\
    ws.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v28603/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v29286/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v25005/EN.Ce\
    rtificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v286\
    12/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    347 v27350/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove363 v29296/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove375 v35068/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove388 v37333/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove401 v37343/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove414 v37582/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1 = true

theorem Row022From000Slice0Cell0 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell1 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell2 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell3 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell4 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell5 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell6 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell7 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell8 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell9 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell10 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell11 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0 : ∀ j : Fin (indexSliceWidth 12 (0 : Fin ((12 + 15) / 16))),
    Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row022From000Slice0Cell0
  · exact Row022From000Slice0Cell1
  · exact Row022From000Slice0Cell2
  · exact Row022From000Slice0Cell3
  · exact Row022From000Slice0Cell4
  · exact Row022From000Slice0Cell5
  · exact Row022From000Slice0Cell6
  · exact Row022From000Slice0Cell7
  · exact Row022From000Slice0Cell8
  · exact Row022From000Slice0Cell9
  · exact Row022From000Slice0Cell10
  · exact Row022From000Slice0Cell11

theorem Row022From000Tail : ∀ j : Fin 12, Row022From000Claim (indexAfter (n := 34) 22 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row022From000Slice0

theorem Row022From000Check : ∀ j : Fin 34, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 34) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v03156 v03402;v08349 v08920 v10444 v10764;v08363 v08934 v10458 v10778;v\
    09812 v12599 v13040 v13224;v09889 v12670 v13054 v13230;v09903 v12668 v13050 v13217;v09868 v126\
    56 v13046 v13211;v09875 v12663 v13040 v13224;v07722 v10438 v10438 v11292;v07742 v10466 v10473 \
    v11299;v07729 v10424 v10431 v11286"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v03156/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove21 v03402/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove37;v08349/EN.Certificate.ReplayGluingRows.Block073.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08920/EN.Certificate.ReplayGluingRows.Block073.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10444/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10764/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131;v08363/EN.Certificate.Repla\
    yGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08934/EN.Certificat\
    e.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v10458/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v1077\
    8/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    31;v09812/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove57 v12599/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove83 v13040/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove108 v13224/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove135;v09889/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove57 v12670/EN.Certificate.ReplayGluingRows.Block073.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v13054/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v13230/EN.Certificate.ReplayGluingRows.\
    Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v09903/EN.Certificate.ReplayGlu\
    ingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12668/EN.Certificate.Re\
    playGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v13050/EN.Certifi\
    cate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v13217/EN\
    .Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v\
    09868/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove57 v12656/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove83 v13046/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove108 v13211/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove135;v09875/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove57 v12663/EN.Certificate.ReplayGluingRows.Block073.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove83 v13040/EN.Certificate.ReplayGluingRows.Block073.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v13224/EN.Certificate.ReplayGluingRows.Bloc\
    k073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136;v07722/EN.Certificate.ReplayGluingR\
    ows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10438/EN.Certificate.Replay\
    GluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v10438/EN.Certificate\
    .ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v11292/EN.Cer\
    tificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138;v0774\
    2/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    4 v10466/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove87 v10473/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove116 v11299/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove138;v07729/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove64 v10424/EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove87 v10431/EN.Certificate.ReplayGluingRows.Block073.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v11286/EN.Certificate.ReplayGluingRows.Block073\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1 = true

theorem Row023From000Slice0Cell0 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell1 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell2 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell3 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell4 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell5 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell6 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell7 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell8 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell9 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell10 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block073.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0 : ∀ j : Fin (indexSliceWidth 11 (0 : Fin ((11 + 15) / 16))),
    Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row023From000Slice0Cell0
  · exact Row023From000Slice0Cell1
  · exact Row023From000Slice0Cell2
  · exact Row023From000Slice0Cell3
  · exact Row023From000Slice0Cell4
  · exact Row023From000Slice0Cell5
  · exact Row023From000Slice0Cell6
  · exact Row023From000Slice0Cell7
  · exact Row023From000Slice0Cell8
  · exact Row023From000Slice0Cell9
  · exact Row023From000Slice0Cell10

theorem Row023From000Tail : ∀ j : Fin 11, Row023From000Claim (indexAfter (n := 34) 23 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row023From000Slice0

theorem Row023From000Check : ∀ j : Fin 34, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 34) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block073.Rows016From000
end
