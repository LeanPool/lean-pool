/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P075

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block072.Rows008From000

open EN.Certificate.ReplayGluingRows.Block072
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01303 v02054;v04220 v05832 v06219 v08667;v02650 v03039;v06374 v08900 v12553 v1270\
    8;v02684 v02960;v06395 v08879 v12563 v12701;v02667 v02963;v06248 v08704 v12558 v12687;v06325 v\
    08795 v12564 v12694;v02574 v02866;v06353 v08830 v12525 v12617;v07575 v12763 v10286 v13475;v076\
    21 v12777 v10304 v13494;v07615 v12788 v10305 v13515;v07587 v12770 v10291 v13487;v07605 v12756 \
    v10285 v13468;v10372 v13564 v14664 v14846;v10398 v13517 v14671 v14746;v10410 v13597 v14683 v14\
    839;v10306 v13518 v14682 v14834;v10339 v13598 v14673 v14853;v10386 v13617 v14663 v14795"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01303/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove12 v02054/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove28;v04220/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove49 v05832/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove80 v06219/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v08667/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147;v02650/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v03039/EN.Certificate.ReplayGlu\
    ingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v06374/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08900/EN.Certifi\
    cate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12553/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v1\
    2708/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve150;v02684/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove16 v02960/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove32;v06395/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove52 v08879/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove83 v12563/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove115 v12701/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v02667/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02963/EN.Certificate.ReplayGluingRow\
    s.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v06248/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08704/EN.Certificate.R\
    eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12558/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v12687/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;\
    v06325/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move52 v08795/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove83 v12564/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove114 v12694/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove150;v02574/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove16 v02866/EN.Certificate.ReplayGluingRows.Block072.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove33;v06353/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v08830/EN.Certificate.ReplayGluingRows.Bloc\
    k072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v12525/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v12617/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v07575/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v12763/EN.Cer\
    tificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v10286\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    9 v13475/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove154;v07621/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove58 v12777/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove90 v10304/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove120 v13494/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove154;v07615/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v12788/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v10305/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v13515/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v07587/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12770/EN.Certifi\
    cate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v10291/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v1\
    3487/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve154;v07605/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove58 v12756/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove90 v10285/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove120 v13468/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove154;v10372/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove63 v13564/EN.Certificate.ReplayGluingRows.Block072.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v14664/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v14846/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v10398/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13517/EN.Certificate\
    .ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v14671/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v14746\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    3;v10410/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove63 v13597/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove94 v14683/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove126 v14839/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove162;v10306/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove63 v13518/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v14682/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v14834/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163;v10339/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v13598/EN.Certificate.Rep\
    layGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v14673/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v14853/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v1\
    0386/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve63 v13617/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove95 v14663/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove130 v14795/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove163"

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
  decide +kernel

theorem Row012From000Slice0Cell1 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)) := by
  decide +kernel

theorem Row012From000Slice0Cell2 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
    ";;;;;;;;;;;;;v16043 v16479 v16960 v18543 v16960 v18543 v24213 v26429 v17278 v24269 v19506 v267\
    19 v19506 v26719 v26984 v36780;v06374 v08900 v09717 v10189;v16574 v17821 v22214 v22798 v18676 \
    v19603 v28309 v28428 v25183 v32113 v32205 v38177 v28353 v32311 v38326 v38583;v06395 v08879 v09\
    697 v10169;v16577 v17818 v22215 v22797 v18671 v19597 v28300 v28402 v25188 v32107 v32208 v3817\
    1 v28360 v32304 v38318 v38575;v06248 v08704 v09657 v10103;v16555 v17792 v22193 v22768 v18641 v\
    19558 v28285 v28375 v25168 v32094 v32172 v38160 v28327 v32280 v38301 v38548;v16567 v17806 v222\
    00 v22776 v18662 v19582 v28300 v28420 v25161 v32114 v32163 v38155 v28335 v32313 v38327 v38584;\
    v06353 v08830 v09642 v10088;v16571 v17811 v22213 v22796 v18667 v19588 v28293 v28385 v25179 v32\
    086 v32202 v38150 v28348 v32270 v38291 v38537;v17129 v22348 v19129 v26196 v24922 v28529 v3259\
    8 v37086 v20156 v31344 v21128 v31465 v29093 v38887 v33420 v39487;v17133 v22351 v19132 v26200 v\
    24927 v28531 v32601 v37088 v20161 v31322 v21119 v31433 v29107 v38889 v33406 v39471;v17122 v223\
    33 v19117 v26182 v24892 v28487 v32602 v37059 v20152 v31335 v21119 v31454 v29104 v38890 v33421 \
    v39488;v17115 v22339 v19102 v26174 v24900 v28504 v32599 v37067 v20139 v31315 v21104 v31414 v29\
    102 v38879 v33379 v39441;v17132 v22354 v19130 v26197 v24918 v28517 v32588 v37069 v20160 v3134\
    3 v21128 v31464 v29084 v38876 v33413 v39479;v18729 v22999 v26304 v30567 v27333 v29199 v37246 v\
    37390 v28569 v38351 v33369 v39265 v37296 v41068 v41262 v41726;v18733 v22994 v26310 v30566 v273\
    28 v29181 v37237 v37346 v28581 v38346 v33372 v39262 v37302 v41024 v41247 v41681;v18735 v23003 \
    v26309 v30568 v27335 v29201 v37249 v37389 v28579 v38331 v33351 v39220 v37304 v41063 v41217 v41\
    711;v18714 v22964 v26295 v30534 v27308 v29147 v37229 v37325 v28548 v38307 v33351 v39237 v3725\
    6 v41003 v41234 v41648;v18720 v22981 v26287 v30543 v27316 v29166 v37237 v37376 v28539 v38297 v\
    33341 v39199 v37266 v41048 v41196 v41698;v18731 v23006 v26308 v30569 v27327 v29187 v37238 v373\
    55 v28574 v38342 v33369 v39255 v37290 v41014 v41241 v41660"

/-- Consecutive entries of Row013From000Witnesses, part 0. -/
noncomputable def Row013From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;v16043/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMo\
    ves.\
    Part0001.maskMove176 v16479/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove205 v16960/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove231 v18543/EN.Certificate.ReplayGluingRows.Block072.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove245 v16960/EN.Certificate.ReplayGluingRows.Block072.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v18543/EN.Certificate.ReplayGluingRows.Bl\
    ock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v24213/EN.Certificate.ReplayGluin\
    gRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26429/EN.Certificate.Rep\
    layGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v17278/EN.Certifi\
    cate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v24269/EN\
    .Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v\
    19506/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove380 v26719/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove393 v19506/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove409 v26719/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove422 v26984/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove437 v36780/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v06374/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v08900/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v09717/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v10189/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173;v16574/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v17821/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 \
    v22214/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move232 v22798/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove246 v18676/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove258 v19603/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove271 v28309/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove285 v28428/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v25183/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v32113/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32205/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v38177/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v28353/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v32311\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    3 v38326/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove439 v38583/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove462;v06395/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove67 v08879/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove135 v09697/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove167 v10169/EN.Certificate.ReplayGluingRows.Block072.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v16577/EN.Certificate.ReplayGluingRows.Block0\
    72.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v17818/EN.Certificate.ReplayGluingRow\
    s.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v22215/EN.Certificate.ReplayG\
    luingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v22797/EN.Certificate\
    .ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v18671/EN.Cer\
    tificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v1959\
    7/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    71 v28300/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove285 v28402/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove307 v25188/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove331 v32107/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove355 v32208/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove381 v38171/EN.Certificate.ReplayGluingRows.Block072.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v28360/EN.Certificate.ReplayGluingRows.Bloc\
    k072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v32304/EN.Certificate.ReplayGluingR\
    ows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v38318/EN.Certificate.Repla\
    yGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v38575/EN.Certifica\
    te.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462;v06248/EN.C\
    ertificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v087\
    04/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    135 v09657/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove167 v10103/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove172;v16555/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove179 v17792/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove208 v22193/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove232 v22768/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v18641/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v19558/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28285/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28375/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v25168/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v3\
    2094/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve355 v32172/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove381 v38160/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove395 v28327/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove410 v32280/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove423 v38301/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v38548/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462;v16567/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v17806/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v22200/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v22776/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v18662/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 \
    v19582/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move271 v28300/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove284 v28420/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove307 v25161/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove332 v32114/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove356 v32163/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v38155/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v28335/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v32313/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v38327/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v38584/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462;v06353\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    7 v08830/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove135 v09642/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove168 v10088/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove173;v16571/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove179 v17811/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove208 v22213/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v22796/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v18667/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v19588/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v28293/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v28385/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v251\
    79/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    331 v32086/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove355 v32202/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove381 v38150/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove395 v28348/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove410 v32270/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove423 v38291/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v38537/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462;v17129/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v22348/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v19129/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v26196/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v2\
    4922/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve261 v28529/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove274 v32598/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove290 v37086/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove312 v20156/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove338 v31344/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v21128/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v31465/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v29093/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v38887/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v33420/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v39487/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466;\
    v17133/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move186 v22351/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove215 v19132/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove235 v26200/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove249 v24927/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove261 v28531/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32601/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v37088/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v20161/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v31322/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v21119/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v31433\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    8 v29107/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove413 v38889/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove426 v33406/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove443 v39471/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove466;v17122/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove187 v22333/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v19117/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v26182/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v24892/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28487/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32602/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v370\
    59/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    312 v20152/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove339 v31335/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove363 v21119/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove384 v31454/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove398 v29104/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove413 v38890/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v33421/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v39488/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466"

/-- Consecutive entries of Row013From000Witnesses, part 1. -/
noncomputable def Row013From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v17115/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 v22339/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v19102/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v2\
    6174/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve249 v24900/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove261 v28504/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove274 v32599/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove290 v37067/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove312 v20139/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v31315/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v21104/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v31414/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v29102/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v38879/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v33379/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 \
    v39441/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move466;v17132/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove186 v22354/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove215 v19130/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove235 v26197/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove249 v24918/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28517/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32588/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v37069/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v20160/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove338 v31343/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v21128\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    5 v31464/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove398 v29084/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove413 v38876/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove426 v33413/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove443 v39479/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove466;v18729/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22999/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v26304/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v30567/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27333/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v29199/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v372\
    46/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    298 v37390/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove322 v28569/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove344 v38351/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove370 v33369/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove388 v39265/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove403 v37296/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v41068/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v41262/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v41726/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473;v18733/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v22994/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v2\
    6310/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve240 v30566/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove253 v27328/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove265 v29181/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove277 v37237/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove297 v37346/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v28581/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v38346/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v33372/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v39262/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v37302/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v41024/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 \
    v41247/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move451 v41681/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove473;v18735/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove197 v23003/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove221 v26309/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove240 v30568/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27335/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v29201/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v37249/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v37389/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v28579/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v38331\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    0 v33351/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove389 v39220/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove403 v37304/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove417 v41063/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove432 v41217/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove451 v41711/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473;v18714/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22964/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v26295/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v30534/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27308/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v291\
    47/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    277 v37229/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove297 v37325/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove322 v28548/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove344 v38307/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove370 v33351/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove388 v39237/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v37256/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v41003/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v41234/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v41648/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473;v18720/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v2\
    2981/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve221 v26287/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove240 v30543/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove253 v27316/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove266 v29166/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove277 v37237/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v37376/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v28539/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v38297/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v33341/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v39199/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v37266/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 \
    v41048/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move432 v41196/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove451 v41698/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove473;v18731/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove197 v23006/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove221 v26308/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v30569/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v27327/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v29187/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v37238/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v37355/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v28574\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    4 v38342/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove370 v33369/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove389 v39255/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove403 v37290/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove417 v41014/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove432 v41241/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove451 v41660/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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

end EN.Certificate.ReplayGluingRows.Block072.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block072.Rows008From000

open EN.Certificate.ReplayGluingRows.Block072
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v03264 v03510;v09146 v12136 v13028 v13387;v03199 v03445;v09153 v12131 v13022 v13\
    381;v03248 v03494;v09110 v12061 v12983 v13342;v09134 v12083 v13002 v13361;v03199 v03445;v0915\
    3 v12131 v13022 v13381;v10358 v13524 v13524 v14637;v10372 v13531 v13564 v14641;v10325 v13537 v\
    13543 v14647;v10325 v13543 v13537 v14647;v10372 v13564 v13531 v14641;v11080 v13899 v14784 v151\
    05;v11087 v13844 v14731 v15060;v11093 v13905 v14791 v15079;v11100 v13912 v14809 v15090;v11106 \
    v13918 v14816 v15117;v11113 v13931 v14823 v15111"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v03264/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove18 v03510/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove34;v09146/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove53 v12136/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove84 v13028/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v13387/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v03199/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03445/EN.Certificate.ReplayG\
    luingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v09153/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v12131/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v13022/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 \
    v13381/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move152;v03248/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove19 v03494/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove35;v09110/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove54 v12061/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove85 v12983/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove117 v13342/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v09134/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v12083/EN.Certificate.ReplayGluingR\
    ows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v13002/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v13361/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v03199/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v0344\
    5/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3\
    7;v09153/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove56 v12131/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove87 v13022/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove118 v13381/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove153;v10358/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove61 v13524/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v13524/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v14637/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156;v10372/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v13531/EN.Certificate.Rep\
    layGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v13564/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v14641/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v1\
    0325/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve60 v13537/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove92 v13543/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove122 v14647/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove156;v10325/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove61 v13543/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove92 v13537/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v14647/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v10372/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v13564/EN.Certificate.ReplayG\
    luingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v13531/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v14641/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v11080\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    4 v13899/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove96 v14784/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0001.maskMove132 v15105/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove164;v11087/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove65 v13844/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove97 v14731/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v15060/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v11093/EN.Certificate.ReplayGluingRows.\
    Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v13905/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v14791/EN.Certificate.Rep\
    layGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v15079/EN.Certifi\
    cate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v11100/EN\
    .Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v1\
    3912/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve97 v14809/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove132 v15090/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove165;v11106/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove64 v13918/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove96 v14816/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove132 v15117/EN.Certificate.ReplayGluingRows.Block072.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v11113/EN.Certificate.ReplayGluingRows.Bloc\
    k072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v13931/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v14823/EN.Certificate.ReplayG\
    luingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v15111/EN.Certificate\
    .ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
    ";;;;;;;;;;;;;;;v17861 v21592 v22951 v23327 v22951 v23327 v31375 v31730 v34790 v43775 v384\
      85 v43920 v38485 v43920 v44919 v44959;v09153 v12131 v12927 v13286;v17862 v21591 v22952 v\
      23326 v22945 v23320 v31371 v31726 v34791 v43774 v38487 v43919 v38486 v43916 v44901 v4494\
      1;v09110 v12061 v12872 v13187;v17854 v21578 v22929 v23296 v22922 v23288 v31357 v31707 v3\
      4786 v43762 v38467 v43889 v38460 v43881 v44909 v44949;v17859 v21583 v22935 v23303 v2294\
      0 v23309 v31364 v31715 v34781 v43755 v38452 v43872 v38473 v43896 v44920 v44960;v09153 v1\
      2131 v12927 v13286;v17862 v21591 v22952 v23326 v22945 v23320 v31371 v31726 v34791 v4377\
      4 v38487 v43919 v38486 v43916 v44901 v44941;v18727 v22995 v22995 v27048 v28567 v31467 v3\
      8350 v38873 v28567 v38350 v31467 v38873 v40976 v45162 v45162 v45346;v18729 v22996 v2299\
      9 v27049 v28569 v31468 v38351 v38874 v28570 v38330 v31455 v38858 v40977 v45159 v45149 v4\
      5328;v18718 v22969 v22977 v27028 v28537 v31415 v38296 v38838 v28561 v38315 v31434 v3885\
      7 v40964 v45139 v45157 v45308;v18718 v22977 v22969 v27028 v28561 v31434 v38315 v38857 v2\
      8537 v38296 v31415 v38838 v40964 v45157 v45139 v45308;v18729 v22999 v22996 v27049 v2857\
      0 v31455 v38330 v38858 v28569 v38351 v31468 v38874 v40977 v45149 v45159 v45328;v19747 v2\
      3359 v27097 v31089 v29248 v31841 v38948 v39122 v35274 v43965 v39252 v44227 v41546 v4524\
      1 v45454 v45551;v19748 v23354 v27098 v31086 v29242 v31816 v38928 v39067 v35276 v43961 v3\
      9254 v44226 v41547 v45178 v45416 v45479;v19749 v23360 v27099 v31090 v29250 v31842 v3894\
      9 v39121 v35275 v43951 v39234 v44207 v41549 v45235 v45449 v45547;v19730 v23334 v27067 v3\
      1037 v29208 v31778 v38916 v39044 v35267 v43937 v39217 v44206 v41551 v45201 v45419 v45491\
      \x3bv19738 v23342 v27076 v31047 v29235 v31799 v38934 v39101 v35253 v43927 v39196 v44185 \
      v41553 v45244 v45439 v45552;v19750 v23362 v27102 v31091 v29251 v31829 v38937 v39077 v352\
      77 v43967 v39256 v44228 v41556 v45220 v45430 v45512"

/-- Consecutive entries of Row015From000Witnesses, part 0. -/
noncomputable def Row015From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;v17861/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mask\
    Move\
    s.Part0001.maskMove181 v21592/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove210 v22951/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove233 v23327/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v22951/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v23327/EN.Certificate.ReplayGluingRows.\
    Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v31375/EN.Certificate.ReplayGlu\
    ingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v31730/EN.Certificate.R\
    eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v34790/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v43775/\
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove35\
    7 v38485/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove382 v43920/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove396 v38485/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove411 v43920/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove424 v44919/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove441 v44959/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v09153/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12131/EN.Certificate.ReplayGluingRow\
    s.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v12927/EN.Certificate.ReplayG\
    luingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v13286/EN.Certificate\
    .ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174;v17862/EN.Cer\
    tificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v2159\
    1/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    12 v22952/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove233 v23326/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove247 v22945/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove259 v23320/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove272 v31371/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove287 v31726/EN.Certificate.ReplayGluingRows.Block072.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v34791/EN.Certificate.ReplayGluingRows.Bloc\
    k072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v43774/EN.Certificate.ReplayGluingR\
    ows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v38487/EN.Certificate.Repla\
    yGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43919/EN.Certifica\
    te.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v38486/EN.C\
    ertificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v43\
    916/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e424 v44901/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove441 v44941/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove464;v09110/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove69 v12061/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove137 v12872/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove169 v13187/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174;v17854/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v21578/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v22929/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v23296/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v22922/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v2\
    3288/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve272 v31357/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove287 v31707/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove309 v34786/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove335 v43762/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove359 v38467/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43889/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v38460/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v43881/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v44909/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v44949/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v17859/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 \
    v21583/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move211 v22935/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove233 v23303/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove247 v22940/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove259 v23309/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove272 v31364/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v31715/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v34781/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v43755/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v38452/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43872/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v38473\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    1 v43896/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove424 v44920/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove441 v44960/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove464;v09153/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove71 v12131/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove139 v12927/EN.Certificate.ReplayGluingRows.Block072.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v13286/EN.Certificate.ReplayGluingRows.Block0\
    72.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v17862/EN.Certificate.ReplayGluingRow\
    s.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v21591/EN.Certificate.ReplayG\
    luingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v22952/EN.Certificate\
    .ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v23326/EN.Cer\
    tificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v2294\
    5/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    60 v23320/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove273 v31371/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove289 v31726/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove311 v34791/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove337 v43774/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove361 v38487/EN.Certificate.ReplayGluingRows.Block072.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v43919/EN.Certificate.ReplayGluingRows.Bloc\
    k072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38486/EN.Certificate.ReplayGluingR\
    ows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v43916/EN.Certificate.Repla\
    yGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v44901/EN.Certifica\
    te.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v44941/EN.C\
    ertificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v18\
    727/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e189 v22995/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove217 v22995/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove236 v27048/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove251 v28567/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove262 v31467/EN.Certificate.ReplayGluingRows.Block072.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38350/EN.Certificate.ReplayGluingRows.Block072.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38873/EN.Certificate.ReplayGluingRows.Bl\
    ock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v28567/EN.Certificate.ReplayGluin\
    gRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v38350/EN.Certificate.Rep\
    layGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31467/EN.Certifi\
    cate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38873/EN\
    .Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v\
    40976/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove415 v45162/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove428 v45162/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove445 v45346/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove467;v18729/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove188 v22996/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22999/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27049/EN.Certificate.ReplayGluingRows.\
    Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v28569/EN.Certificate.ReplayGlu\
    ingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v31468/EN.Certificate.R\
    eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38351/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38874/\
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    5 v28570/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove340 v38330/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove364 v31455/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove386 v38858/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove400 v40977/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove414 v45159/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v45149/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v45328/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468;v18718/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v22969/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22977/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v270\
    28/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    250 v28537/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove262 v31415/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove275 v38296/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove291 v38838/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove314 v28561/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove340 v38315/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31434/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38857/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v40964/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v45139/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45157/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v4\
    5308/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve467;v18718/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove189 v22977/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove217 v22969/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove236 v27028/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove251 v28561/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v31434/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38315/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38857/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v28537/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v38296/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31415/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 \
    v38838/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move399 v40964/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove415 v45157/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove429 v45139/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove444 v45308/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove468;v18729/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22999/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22996/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27049/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28570/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v31455/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38330\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    1 v38858/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove315 v28569/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove340 v38351/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove364 v31468/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove386 v38874/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove399 v40977/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v45149/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45159/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v45328/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467"

/-- Consecutive entries of Row015From000Witnesses, part 1. -/
noncomputable def Row015From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19747/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23359/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v270\
    97/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    241 v31089/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove254 v29248/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove267 v31841/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove278 v38948/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove300 v39122/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove323 v35274/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v43965/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v39252/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44227/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41546/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45241/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v4\
    5454/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve452 v45551/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove474;v19748/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove199 v23354/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove223 v27098/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove241 v31086/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29242/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31816/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38928/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v39067/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35276/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v43961/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 \
    v39254/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move390 v44226/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove404 v41547/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove418 v45178/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove433 v45416/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove452 v45479/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19749/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23360/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v27099/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31090/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29250/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31842\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    8 v38949/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove300 v39121/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove323 v35275/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove345 v43951/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove371 v39234/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove390 v44207/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v41549/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45235/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v45449/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v45547/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19730/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v233\
    34/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    223 v27067/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove241 v31037/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove254 v29208/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove267 v31778/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove278 v38916/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove300 v39044/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35267/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v43937/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v39217/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44206/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41551/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v4\
    5201/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve433 v45419/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove453 v45491/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove474;v19738/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove198 v23342/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove222 v27076/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31047/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29235/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31799/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38934/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v39101/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35253/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 \
    v43927/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move371 v39196/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove390 v44185/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove404 v41553/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove418 v45244/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove433 v45439/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v45552/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19750/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v23362/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v27102/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31091/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29251\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    7 v31829/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove278 v38937/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove301 v39077/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove323 v35277/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove346 v43967/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove372 v39256/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44228/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41556/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45220/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v45430/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v45512/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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

end EN.Certificate.ReplayGluingRows.Block072.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block072.Rows016From000

open EN.Certificate.ReplayGluingRows.Block072
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v03149 v03395;v09166 v12119 v12913 v13272;v03178 v03424;v09124 v12055 v12899 v\
    13258;v09141 v12078 v12906 v13265;v03165 v03411;v09177 v12124 v12920 v13279;v10365 v13470 v135\
    57 v14619;v10386 v13477 v13617 v14618;v10332 v13489 v13584 v14624;v10346 v13496 v13551 v14631;\
    v10398 v13517 v13590 v14630;v11087 v13844 v14699 v14930;v11126 v13837 v14692 v14916;v11133 v13\
    851 v14706 v14923;v11147 v13865 v14711 v14937;v11154 v13872 v14717 v14951;v11168 v13893 v1471\
    6 v14944"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v03149/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove18 v03395/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove34;v09166/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove53 v12119/EN.Certificate.ReplayGluingRows.Block072.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove84 v12913/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v13272/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v03178/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03424/EN.Certificate.Repla\
    yGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v09124/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove54 v12055/EN.Cer\
    tificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12899\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    7 v13258/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove152;v09141/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove53 v12078/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove84 v12906/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove117 v13265/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove152;v03165/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03411/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v09177/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v12124/EN.Certificate.ReplayGluin\
    gRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v12920/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v13279/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v10365/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v13\
    470/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e92 v13557/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove122 v14619/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove156;v10386/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove60 v13477/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove92 v13617/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove121 v14618/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v10332/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v13489/EN.Certificate.ReplayGluingRow\
    s.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v13584/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v14624/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v10346/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v13496/\
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 \
    v13551/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move121 v14631/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove156;v10398/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove60 v13517/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove92 v13590/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove122 v14630/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v11087/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v13844/EN.Certificate.ReplayGluingRows.Bl\
    ock072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v14699/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v14930/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v11126/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v13837/EN.C\
    ertificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v146\
    92/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    132 v14916/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove164;v11133/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove64 v13851/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove96 v14706/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove132 v14923/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove164;v11147/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v13865/EN.Certificate.ReplayGluingRows.Block0\
    72.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v14711/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v14937/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v11154/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v13872/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v14717/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 \
    v14951/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move164;v11168/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove64 v13893/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove96 v14716/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove133 v14944/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove164"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
    ";;;;;;;;;;;;;;;;;v17864 v21589 v22946 v23318 v22946 v23318 v31368 v31723 v34794 v43772 v38489 \
    v43914 v38489 v43914 v44897 v44937;v09124 v12055 v12866 v13181;v17856 v21577 v22927 v23293 v22\
    923 v23287 v31355 v31705 v34788 v43761 v38468 v43887 v38462 v43880 v44898 v44938;v17860 v2158\
    2 v22933 v23300 v22941 v23308 v31362 v31713 v34782 v43754 v38453 v43870 v38475 v43895 v44903 v\
    44943;v09177 v12124 v12920 v13279;v17866 v21590 v22947 v23319 v22947 v23319 v31369 v31724 v347\
    96 v43773 v38491 v43915 v38491 v43915 v44900 v44940;v18728 v22990 v22997 v27040 v28568 v31464 \
    v38341 v38868 v28572 v38345 v31469 v38871 v40978 v45152 v45164 v45345;v18731 v22991 v23006 v27\
    041 v28574 v31465 v38342 v38868 v28584 v38328 v31457 v38856 v40981 v45151 v45148 v45327;v1871\
    9 v22968 v22979 v27024 v28538 v31414 v38293 v38836 v28566 v38313 v31436 v38855 v40966 v45137 v\
    45156 v45306;v18721 v22976 v22971 v27025 v28562 v31433 v38312 v38854 v28542 v38294 v31417 v388\
    37 v40968 v45155 v45138 v45307;v18733 v22994 v23001 v27042 v28575 v31454 v38327 v38854 v28581 \
    v38346 v31471 v38872 v40983 v45147 v45161 v45326;v19748 v23354 v27091 v31064 v29249 v31838 v38\
    946 v39112 v35276 v43961 v39253 v44220 v41548 v45228 v45436 v45521;v19752 v23353 v27092 v3106\
    3 v29243 v31815 v38924 v39063 v35284 v43960 v39258 v44219 v41559 v45176 v45411 v45474;v19753 v\
    23355 v27093 v31065 v29255 v31839 v38947 v39111 v35280 v43950 v39235 v44203 v41569 v45227 v454\
    35 v45520;v19732 v23333 v27066 v31032 v29209 v31777 v38915 v39040 v35270 v43936 v39218 v44202 \
    v41563 v45199 v45417 v45486;v19739 v23341 v27075 v31042 v29236 v31798 v38933 v39097 v35255 v43\
    926 v39197 v44182 v41571 v45231 v45437 v45522;v19755 v23358 v27096 v31066 v29256 v31828 v3893\
    3 v39073 v35286 v43964 v39260 v44221 v41574 v45218 v45428 v45507"

/-- Consecutive entries of Row017From000Witnesses, part 0. -/
noncomputable def Row017From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;v17864/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Ma\
    skMo\
    ves.Part0001.maskMove181 v21589/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove210 v22946/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove233 v23318/EN.Certificate.ReplayGluingRows.Block072.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v22946/EN.Certificate.ReplayGluingRows.Block0\
    72.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v23318/EN.Certificate.ReplayGluingRow\
    s.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v31368/EN.Certificate.ReplayG\
    luingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v31723/EN.Certificate\
    .ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v34794/EN.Cer\
    tificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v4377\
    2/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    57 v38489/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove382 v43914/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove396 v38489/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove411 v43914/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove424 v44897/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove441 v44937/EN.Certificate.ReplayGluingRows.Block072.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v09124/EN.Certificate.ReplayGluingRows.Bloc\
    k072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v12055/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v12866/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v13181/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174;v17856/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183 v215\
    77/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    212 v22927/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove233 v23293/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove247 v22923/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove259 v23287/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove272 v31355/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove287 v31705/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v34788/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v43761/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v38468/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43887/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v38462/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v4\
    3880/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve424 v44898/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove440 v44938/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove463;v17860/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove182 v21582/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove211 v22933/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v23300/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v22941/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v23308/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v31362/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v31713/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v34782/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 \
    v43754/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move358 v38453/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove382 v43870/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove396 v38475/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove411 v43895/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove424 v44903/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v44943/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v09177/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v12124/EN.Certificate.ReplayGlu\
    ingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v12920/EN.Certificate.R\
    eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v13279/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v17866/\
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove18\
    1 v21590/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove210 v22947/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove233 v23319/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove247 v22947/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove260 v23319/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove273 v31369/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v31724/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v34796/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v43773/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v38491/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43915/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v384\
    91/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    412 v43915/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove425 v44900/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove442 v44940/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove465;v18728/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove188 v22990/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove217 v22997/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27040/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v28568/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v31464/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38341/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38868/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v2\
    8572/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve340 v38345/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove364 v31469/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove386 v38871/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove399 v40978/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove414 v45152/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v45164/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v45345/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v18731/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v22991/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v23006/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27041/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 \
    v28574/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move262 v31465/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove275 v38342/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove291 v38868/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove315 v28584/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove340 v38328/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31457/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38856/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v40981/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v45151/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v45148/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v45327\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    8;v18719/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove188 v22968/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove217 v22979/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove236 v27024/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove250 v28538/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove262 v31414/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38293/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38836/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v28566/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v38313/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31436/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v388\
    55/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    399 v40966/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove414 v45137/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove429 v45156/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove444 v45306/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove467;v18721/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove189 v22976/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22971/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27025/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28562/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v31433/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38312/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v3\
    8854/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve314 v28542/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove340 v38294/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove364 v31417/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove386 v38837/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove399 v40968/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v45155/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v45138/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v45307/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468;v18733/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v22994/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v23001/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 \
    v27042/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move250 v28575/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove262 v31454/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove275 v38327/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove291 v38854/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove315 v28581/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v38346/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31471/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38872/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v40983/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v45147/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45161\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    5 v45326/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove467;v19748/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove198 v23354/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove222 v27091/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove241 v31064/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove254 v29249/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31838/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38946/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v39112/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35276/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v43961/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v392\
    53/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    390 v44220/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove404 v41548/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove418 v45228/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove433 v45436/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove452 v45521/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove474"

/-- Consecutive entries of Row017From000Witnesses, part 1. -/
noncomputable def Row017From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19752/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23353/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v27092/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31063/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29243/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31815/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v3\
    8924/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve301 v39063/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove323 v35284/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove345 v43960/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove371 v39258/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove390 v44219/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41559/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45176/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v45411/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v45474/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19753/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23355/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 \
    v27093/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move241 v31065/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove254 v29255/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove267 v31839/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove278 v38947/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove300 v39111/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35280/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v43950/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v39235/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44203/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v41569/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45227\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    3 v45435/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove452 v45520/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove474;v19732/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove199 v23333/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove223 v27066/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove241 v31032/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29209/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31777/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38915/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v39040/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35270/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v439\
    36/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    372 v39218/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove390 v44202/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove404 v41563/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove419 v45199/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove433 v45417/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove453 v45486/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19739/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23341/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v27075/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31042/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29236/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v3\
    1798/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve278 v38933/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove300 v39097/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove323 v35255/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove345 v43926/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove371 v39197/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44182/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41571/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v45231/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v45437/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v45522/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19755/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 \
    v23358/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move222 v27096/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove241 v31066/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove254 v29256/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove267 v31828/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove278 v38933/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v39073/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35286/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v43964/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v39260/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44221/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41574\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    8 v45218/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove433 v45428/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove453 v45507/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove474"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row017From000WitnessesChunk0 ++ Row017From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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

end EN.Certificate.ReplayGluingRows.Block072.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block072.Rows016From000

open EN.Certificate.ReplayGluingRows.Block072
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v03236 v03482;v09098 v12029 v12853 v13168;v09104 v12035 v12859 v13174;v0317\
    8 v03424;v09124 v12055 v12866 v13181;v10292 v13490 v13490 v14625;v10306 v13497 v13518 v14632;v\
    10287 v13471 v13478 v14620;v10287 v13478 v13471 v14620;v10306 v13518 v13497 v14632;v11100 v139\
    12 v14755 v14991;v11147 v13865 v14743 v14977;v11181 v13944 v14748 v14984;v11207 v13976 v14762 \
    v14998;v11214 v13983 v14776 v15012;v11228 v14004 v14769 v15005"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v03236/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove18 v03482/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove34;v09098/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove53 v12029/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v12853/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v13168/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v09104/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v12035/EN.Certificate.Rep\
    layGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v12859/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v13174/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v0\
    3178/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve21 v03424/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove37;v09124/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove55 v12055/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove86 v12866/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove118 v13181/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove153;v10292/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v13490/EN.Certificate.ReplayGluingRows.Block0\
    72.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v13490/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v14625/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v10306/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v13497/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v13518/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 \
    v14632/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move158;v10287/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove60 v13471/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove93 v13478/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove121 v14620/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove158;v10287/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v13478/EN.Certificate.ReplayGluingRows.Block072.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v13471/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v14620/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159;v10306/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v13518/EN.Certifica\
    te.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v13497/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v146\
    32/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    159;v11100/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove64 v13912/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove96 v14755/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove133 v14991/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove164;v11147/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove65 v13865/EN.Certificate.ReplayGluingRows.Block072.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v14743/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v14977/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v11181/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v13944/EN.Certificate.R\
    eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v14748/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v14984/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;\
    v11207/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move64 v13976/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove96 v14762/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove133 v14998/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove164;v11214/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove64 v13983/EN.Certificate.ReplayGluingRows.Block072.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove96 v14776/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v15012/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v11228/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v14004/EN.Certificate.Repla\
    yGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v14769/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v15005/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
    ";;;;;;;;;;;;;;;;;;;v17852 v21573 v22917 v23281 v22917 v23281 v31350 v31699 v34785 v43757 \
      v38456 v43874 v38456 v43874 v44907 v44947;v17853 v21574 v22918 v23282 v22926 v23291 v313\
      52 v31701 v34780 v43750 v38447 v43864 v38464 v43883 v44911 v44951;v09124 v12055 v12899 v\
      13258;v17856 v21577 v22923 v23287 v22927 v23293 v31355 v31705 v34788 v43761 v38462 v4388\
      0 v38468 v43887 v44898 v44938;v18712 v22960 v22960 v27019 v28546 v31425 v38306 v38848 v2\
      8546 v38306 v31425 v38848 v40972 v45163 v45163 v45339;v18714 v22961 v22964 v27020 v2854\
      8 v31426 v38307 v38849 v28549 v38301 v31422 v38843 v40973 v45160 v45145 v45324;v18710 v2\
      2956 v22957 v27015 v28534 v31408 v38288 v38833 v28545 v38299 v31419 v38840 v40963 v4513\
      5 v45153 v45304;v18710 v22957 v22956 v27015 v28545 v31419 v38299 v38840 v28534 v38288 v3\
      1408 v38833 v40963 v45153 v45135 v45304;v18714 v22964 v22961 v27020 v28549 v31422 v3830\
      1 v38843 v28548 v38307 v31426 v38849 v40973 v45145 v45160 v45324;v19730 v23334 v27057 v3\
      1026 v29218 v31789 v38925 v39094 v35267 v43937 v39207 v44196 v41552 v45242 v45447 v45536\
      \x3bv19732 v23333 v27058 v31025 v29217 v31784 v38921 v39060 v35270 v43936 v39209 v44195 \
      v41562 v45179 v45413 v45476;v19733 v23335 v27059 v31027 v29220 v31790 v38926 v39093 v352\
      68 v43933 v39204 v44190 v41577 v45236 v45446 v45535;v19727 v23329 v27053 v31018 v29204 v\
      31770 v38912 v39037 v35266 v43931 v39202 v44187 v41560 v45202 v45415 v45488;v19728 v2333\
      0 v27054 v31019 v29216 v31782 v38919 v39088 v35252 v43922 v39190 v44179 v41569 v45249 v4\
      5435 v45537;v19735 v23338 v27062 v31028 v29221 v31786 v38922 v39070 v35272 v43940 v3921\
      1 v44197 v41578 v45221 v45426 v45509"

/-- Consecutive entries of Row019From000Witnesses, part 0. -/
noncomputable def Row019From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v17852/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
    Mask\
    Moves.Part0001.maskMove181 v21573/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove210 v22917/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove233 v23281/EN.Certificate.ReplayGluingRows.Block072.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v22917/EN.Certificate.ReplayGluingRows.Bloc\
    k072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v23281/EN.Certificate.ReplayGluingR\
    ows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v31350/EN.Certificate.Repla\
    yGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v31699/EN.Certifica\
    te.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v34785/EN.C\
    ertificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v43\
    757/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e357 v38456/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove382 v43874/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove396 v38456/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove411 v43874/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove424 v44907/EN.Certificate.ReplayGluingRows.Block072.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove441 v44947/EN.Certificate.ReplayGluingRows.Block072.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v17853/EN.Certificate.ReplayGluingRows.Bl\
    ock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182 v21574/EN.Certificate.ReplayGluin\
    gRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v22918/EN.Certificate.Rep\
    layGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v23282/EN.Certifi\
    cate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v22926/EN\
    .Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v\
    23291/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove272 v31352/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove286 v31701/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove308 v34780/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove334 v43750/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove358 v38447/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v43864/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v38464/EN.Certificate.ReplayGluingRows.\
    Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v43883/EN.Certificate.ReplayGlu\
    ingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v44911/EN.Certificate.R\
    eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440 v44951/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v09124/\
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 \
    v12055/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move138 v12899/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove170 v13258/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove175;v17856/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove184 v21577/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove213 v22923/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v23287/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v22927/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v23293/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v31355/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v31705/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v34788\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    6 v43761/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove360 v38462/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove383 v43880/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove397 v38468/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove412 v43887/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove425 v44898/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v44938/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v18712/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22960/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22960/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27019/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v285\
    46/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    262 v31425/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove275 v38306/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove291 v38848/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove314 v28546/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove340 v38306/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove364 v31425/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38848/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v40972/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v45163/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v45163/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v45339/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v1\
    8714/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve188 v22961/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove217 v22964/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove236 v27020/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove250 v28548/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove262 v31426/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38307/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38849/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v28549/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v38301/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31422/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38843/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 \
    v40973/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move414 v45160/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove428 v45145/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove444 v45324/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove468;v18710/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove188 v22956/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22957/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27015/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v28534/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v31408/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38288/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38833\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    4 v28545/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove340 v38299/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove364 v31419/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove386 v38840/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove399 v40963/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove414 v45135/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45153/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v45304/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v18710/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22957/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22956/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v270\
    15/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    251 v28545/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove262 v31419/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove275 v38299/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove291 v38840/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove314 v28534/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove340 v38288/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31408/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38833/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v40963/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v45153/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45135/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v4\
    5304/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve468;v18714/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove189 v22964/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove217 v22961/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove236 v27020/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove251 v28549/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v31422/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38301/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38843/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v28548/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v38307/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31426/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 \
    v38849/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move399 v40973/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove415 v45145/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove429 v45160/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove445 v45324/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove467;v19730/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23334/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v27057/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31026/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29218/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31789/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38925\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    0 v39094/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove323 v35267/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove345 v43937/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove371 v39207/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove390 v44196/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove404 v41552/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45242/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v45447/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v45536/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19732/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23333/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v270\
    58/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    241 v31025/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove254 v29217/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove267 v31784/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove278 v38921/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove301 v39060/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove323 v35270/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v43936/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v39209/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44195/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41562/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45179/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v4\
    5413/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve452 v45476/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove474"

/-- Consecutive entries of Row019From000Witnesses, part 1. -/
noncomputable def Row019From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19733/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove198 v23335/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove222 v27059/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove241 v31027/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29220/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31790/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38926/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v39093/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35268/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v43933/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 \
    v39204/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move390 v44190/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove404 v41577/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove419 v45236/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove433 v45446/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove452 v45535/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19727/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23329/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v27053/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31018/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29204/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31770\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    8 v38912/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove300 v39037/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove323 v35266/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove345 v43931/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove371 v39202/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove390 v44187/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41560/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v45202/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v45415/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v45488/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19728/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v233\
    30/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    222 v27054/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove241 v31019/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove254 v29216/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove267 v31782/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove278 v38919/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove300 v39088/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35252/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v43922/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v39190/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44179/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41569/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v4\
    5249/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve433 v45435/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove453 v45537/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove474;v19735/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove198 v23338/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove222 v27062/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31028/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29221/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31786/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38922/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v39070/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35272/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 \
    v43940/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move371 v39211/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove390 v44197/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove404 v41578/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove419 v45221/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove433 v45426/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v45509/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row019From000WitnessesChunk0 ++ Row019From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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

end EN.Certificate.ReplayGluingRows.Block072.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block072.Rows016From000

open EN.Certificate.ReplayGluingRows.Block072
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v17858 v21580 v22932 v23298 v22932 v23298 v31359 v31709 v34779 v43751 v384\
    49 v43866 v38449 v43866 v44923 v44963;v09141 v12078 v12906 v13265;v17860 v21582 v22941 v23308 \
    v22933 v23300 v31362 v31713 v34782 v43754 v38475 v43895 v38453 v43870 v44903 v44943;v18724 v22\
    984 v22984 v27034 v28554 v31442 v38323 v38864 v28554 v38323 v31442 v38864 v40957 v45165 v4516\
    5 v45342;v18726 v22985 v22988 v27035 v28556 v31443 v38324 v38865 v28557 v38318 v31439 v38853 v\
    40958 v45161 v45146 v45325;v18717 v22967 v22975 v27023 v28535 v31410 v38290 v38835 v28553 v383\
    09 v31429 v38851 v40955 v45136 v45154 v45305;v18717 v22975 v22967 v27023 v28553 v31429 v38309 \
    v38851 v28535 v38290 v31410 v38835 v40955 v45154 v45136 v45305;v18726 v22988 v22985 v27035 v28\
    557 v31439 v38318 v38853 v28556 v38324 v31443 v38865 v40958 v45146 v45161 v45325;v19743 v2334\
    8 v27084 v31056 v29227 v31808 v38941 v39107 v35260 v43945 v39226 v44214 v41550 v45245 v45455 v\
    45554;v19744 v23347 v27085 v31055 v29226 v31803 v38923 v39062 v35262 v43944 v39228 v44213 v415\
    51 v45182 v45419 v45482;v19745 v23349 v27086 v31057 v29229 v31809 v38942 v39106 v35261 v43942 \
    v39223 v44201 v41552 v45239 v45447 v45550;v19729 v23331 v27065 v31031 v29205 v31772 v38914 v39\
    039 v35259 v43932 v39213 v44199 v41547 v45205 v45416 v45494;v19737 v23340 v27074 v31041 v2922\
    5 v31793 v38930 v39096 v35251 v43923 v39192 v44181 v41548 v45257 v45436 v45557;v19746 v23351 v\
    27089 v31058 v29230 v31805 v38932 v39072 v35263 v43947 v39230 v44215 v41554 v45224 v45427 v455\
    15"

/-- Consecutive entries of Row020From000Witnesses, part 0. -/
noncomputable def Row020From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v17858/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .Mas\
    kMoves.Part0001.maskMove181 v21580/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove210 v22932/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove233 v23298/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v22932/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v23298/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v31359/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v31709/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v34779/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v4\
    3751/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve357 v38449/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove382 v43866/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove396 v38449/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove411 v43866/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove424 v44923/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v44963/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v09141/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v12078/EN.Certificate.ReplayGluin\
    gRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v12906/EN.Certificate.Rep\
    layGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v13265/EN.Certifi\
    cate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v17860/EN\
    .Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185 v\
    21582/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove214 v22941/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove234 v23308/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove248 v22933/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove260 v23300/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove273 v31362/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v31713/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v34782/EN.Certificate.ReplayGluingRows.\
    Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v43754/EN.Certificate.ReplayGlu\
    ingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v38475/EN.Certificate.R\
    eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v43895/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v38453/\
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    2 v43870/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove425 v44903/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove442 v44943/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove465;v18724/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove189 v22984/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove217 v22984/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27034/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28554/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v31442/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38323/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38864/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v285\
    54/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    340 v38323/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove364 v31442/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove386 v38864/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove399 v40957/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove415 v45165/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove428 v45165/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v45342/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v18726/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188 v22985/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22988/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27035/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v2\
    8556/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve262 v31443/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove275 v38324/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove291 v38865/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove314 v28557/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove340 v38318/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31439/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38853/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v40958/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v45161/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45146/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v45325/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468;\
    v18717/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move188 v22967/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove217 v22975/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove236 v27023/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove250 v28535/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove262 v31410/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38290/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38835/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v28553/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v38309/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31429/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38851\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    9 v40955/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove414 v45136/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove429 v45154/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove444 v45305/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove467;v18717/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove189 v22975/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22967/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27023/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28553/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v31429/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38309/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v388\
    51/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    314 v28535/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove340 v38290/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove364 v31410/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove386 v38835/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove399 v40955/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove415 v45154/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45136/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v45305/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468;v18726/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22988/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22985/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v2\
    7035/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve251 v28557/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove262 v31439/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove275 v38318/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove291 v38853/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove315 v28556/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v38324/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31443/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38865/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v40958/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v45146/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45161/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 \
    v45325/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move467;v19743/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove198 v23348/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove222 v27084/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove241 v31056/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove254 v29227/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31808/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38941/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v39107/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35260/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v43945/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v39226\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    0 v44214/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove404 v41550/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove419 v45245/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove433 v45455/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove452 v45554/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove474;v19744/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v23347/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v27085/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31055/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29226/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31803/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v389\
    23/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    301 v39062/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove323 v35262/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove346 v43944/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove372 v39228/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove390 v44213/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove404 v41551/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v45182/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v45419/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v45482/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19745/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23349/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v2\
    7086/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve241 v31057/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove254 v29229/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove267 v31809/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove278 v38942/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove300 v39106/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35261/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v43942/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v39223/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44201/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v41552/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v45239/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 \
    v45447/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move453 v45550/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove474"

/-- Consecutive entries of Row020From000Witnesses, part 1. -/
noncomputable def Row020From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19729/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove199 v23331/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove223 v27065/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove241 v31031/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29205/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31772/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38914/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v39039/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35259/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v43932\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    2 v39213/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove390 v44199/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove404 v41547/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove419 v45205/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove433 v45416/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove453 v45494/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19737/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23340/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v27074/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31041/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29225/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v317\
    93/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    278 v38930/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove300 v39096/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove323 v35251/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove345 v43923/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove371 v39192/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove390 v44181/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41548/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v45257/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v45436/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v45557/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19746/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v2\
    3351/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve223 v27089/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove241 v31058/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove254 v29230/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove267 v31805/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove278 v38932/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v39072/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35263/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v43947/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v39230/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44215/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41554/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 \
    v45224/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move433 v45427/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove453 v45515/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove474"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
    ";;;;;;;;;;;;;;;;;;;;;v03149 v03395;v09166 v12119 v12913 v13272;v10365 v13557 v13470 v14619;v10\
    398 v13590 v13517 v14630;v10346 v13551 v13496 v14631;v10332 v13584 v13489 v14624;v10386 v1361\
    7 v13477 v14618;v11113 v13931 v14798 v15036;v11168 v13893 v14749 v15023;v11194 v13963 v14835 v\
    15029;v11228 v14004 v14840 v15028;v11241 v14023 v14854 v15042;v11254 v14049 v14847 v15035"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v03149/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove20 v03395/EN.Certificate.ReplayGluingRows.Block072.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v09166/EN.Certificate.ReplayGluingRows.Blo\
      ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v12119/EN.Certificate.ReplayG\
      luingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12913/EN.Certif\
      icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v1\
      3272/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
      maskMove153;v10365/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove61 v13557/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove92 v13470/EN.Certificate.ReplayGluingRows.Block072.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v14619/EN.Certificate.ReplayGluingRo\
      ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v10398/EN.Certificate.\
      ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v13590/EN\
      .Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e92 v13517/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove122 v14630/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove161;v10346/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v13551/EN.Certificate.ReplayGluingRows.Bloc\
      k072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v13496/EN.Certificate.ReplayGl\
      uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v14631/EN.Certif\
      icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160;v1\
      0332/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove61 v13584/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove93 v13489/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove122 v14624/EN.Certificate.ReplayGluingRows.Block072.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v10386/EN.Certificate.ReplayGluingRo\
      ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v13617/EN.Certificate.R\
      eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v13477/EN.\
      Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
      122 v14618/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove161;v11113/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove64 v13931/EN.Certificate.ReplayGluingRows.Block072.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove96 v14798/EN.Certificate.ReplayGluingRows.Block\
      072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v15036/EN.Certificate.ReplayGl\
      uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v11168/EN.Certif\
      icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v13\
      893/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove97 v14749/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove132 v15023/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove165;v11194/EN.Certificate.ReplayGluingRows.Block072.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v13963/EN.Certificate.ReplayGluingRow\
      s.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v14835/EN.Certificate.Re\
      playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v15029/EN.\
      Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      164;v11228/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove65 v14004/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove97 v14840/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove133 v15028/EN.Certificate.ReplayGluingRows.Block\
      072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v11241/EN.Certificate.ReplayGl\
      uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v14023/EN.Certifi\
      cate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v148\
      54/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove133 v15042/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove165;v11254/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove64 v14049/EN.Certificate.ReplayGluingRows.Block072.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v14847/EN.Certificate.ReplayGluingRows\
      .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v15035/EN.Certificate.Re\
      playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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

end EN.Certificate.ReplayGluingRows.Block072.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block072.Rows016From000

open EN.Certificate.ReplayGluingRows.Block072
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v17864 v21589 v22946 v23318 v22946 v23318 v31368 v31723 v34794 v43772 v3\
    8489 v43914 v38489 v43914 v44897 v44937;v18728 v22997 v22990 v27040 v28572 v31469 v38345 v3887\
    1 v28568 v38341 v31464 v38868 v40978 v45164 v45152 v45345;v18733 v23001 v22994 v27042 v28581 v\
    31471 v38346 v38872 v28575 v38327 v31454 v38854 v40983 v45161 v45147 v45326;v18721 v22971 v229\
    76 v27025 v28542 v31417 v38294 v38837 v28562 v38312 v31433 v38854 v40968 v45138 v45155 v45307;\
    v18719 v22979 v22968 v27024 v28566 v31436 v38313 v38855 v28538 v38293 v31414 v38836 v40966 v45\
    156 v45137 v45306;v18731 v23006 v22991 v27041 v28584 v31457 v38328 v38856 v28574 v38342 v3146\
    5 v38868 v40981 v45148 v45151 v45327;v19750 v23362 v27100 v31077 v29253 v31843 v38950 v39119 v\
    35277 v43967 v39255 v44224 v41557 v45243 v45451 v45542;v19755 v23358 v27105 v31076 v29247 v318\
    18 v38926 v39065 v35286 v43964 v39262 v44223 v41567 v45180 v45414 v45477;v19757 v23365 v27109 \
    v31078 v29262 v31845 v38953 v39118 v35281 v43953 v39237 v44204 v41581 v45237 v45448 v45541;v19\
    735 v23338 v27070 v31034 v29213 v31780 v38917 v39042 v35272 v43940 v39220 v44204 v41565 v4520\
    3 v45418 v45489;v19741 v23345 v27079 v31044 v29240 v31801 v38936 v39099 v35256 v43929 v39199 v\
    44183 v41573 v45253 v45438 v45543;v19759 v23369 v27114 v31079 v29265 v31831 v38935 v39075 v352\
    89 v43971 v39265 v44224 v41583 v45222 v45429 v45510"

/-- Consecutive entries of Row022From000Witnesses, part 0. -/
noncomputable def Row022From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v17864/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.M\
    askMoves.Part0001.maskMove184 v21589/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove213 v22946/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v23318/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v22946/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v23318/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v31368/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v31723/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v34794/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 \
    v43772/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move360 v38489/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove383 v43914/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove397 v38489/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove412 v43914/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove425 v44897/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v44937/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v18728/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22997/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22990/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27040/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v28572\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    2 v31469/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove275 v38345/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove291 v38871/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove314 v28568/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove340 v38341/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove364 v31464/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38868/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v40978/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v45164/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v45152/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v45345/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468;v187\
    33/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    189 v23001/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove217 v22994/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove236 v27042/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove251 v28581/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove262 v31471/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove275 v38346/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38872/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v28575/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v38327/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31454/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38854/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v4\
    0983/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve414 v45161/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove428 v45147/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove444 v45326/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove468;v18721/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove188 v22971/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22976/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27025/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v28542/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v31417/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38294/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38837/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 \
    v28562/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move340 v38312/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove364 v31433/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove386 v38854/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove399 v40968/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove414 v45138/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45155/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v45307/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467;v18719/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v22979/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v22968/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v27024\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    1 v28566/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove262 v31436/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove275 v38313/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove291 v38855/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove314 v28538/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove340 v38293/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31414/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v38836/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v40966/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v45156/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45137/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v453\
    06/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    468;v18731/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove189 v23006/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove217 v22991/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove236 v27041/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove251 v28584/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove262 v31457/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v38328/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v38856/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v28574/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v38342/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove364 v31465/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v3\
    8868/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve400 v40981/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove415 v45148/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove429 v45151/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove445 v45327/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove467;v19750/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23362/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v27100/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31077/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29253/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31843/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38950/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 \
    v39119/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move323 v35277/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove345 v43967/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove371 v39255/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove390 v44224/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove404 v41557/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45243/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v45451/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v45542/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19755/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v23358/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v27105\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    1 v31076/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove254 v29247/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove267 v31818/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove278 v38926/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove301 v39065/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove323 v35286/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v43964/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v39262/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44223/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41567/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v45180/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v454\
    14/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    452 v45477/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove474;v19757/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove198 v23365/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove222 v27109/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove241 v31078/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove254 v29262/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31845/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38953/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v39118/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35281/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v43953/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v3\
    9237/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve390 v44204/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove405 v41581/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove418 v45237/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove433 v45448/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove453 v45541/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove474;v19735/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v23338/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v27070/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v31034/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29213/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31780/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 \
    v38917/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move301 v39042/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove323 v35272/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove346 v43940/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove372 v39220/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove390 v44204/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41565/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v45203/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v45418/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v45489/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474"

/-- Consecutive entries of Row022From000Witnesses, part 1. -/
noncomputable def Row022From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v19741/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v23345\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    2 v27079/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove241 v31044/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove254 v29240/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove267 v31801/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove278 v38936/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove300 v39099/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35256/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v43929/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v39199/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v44183/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v41573/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v452\
    53/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    433 v45438/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove453 v45543/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove474;v19759/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove198 v23369/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove222 v27114/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove241 v31079/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v29265/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v31831/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v38935/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v39075/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v35289/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v4\
    3971/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve371 v39265/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove390 v44224/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove405 v41583/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove419 v45222/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove433 v45429/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v45510/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove474"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row022From000WitnessesChunk0 ++ Row022From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
    ";;;;;;;;;;;;;;;;;;;;;;;v19947 v23791 v27952 v33412 v27952 v33412 v41121 v41907 v23791 v44\
      819 v33412 v45158 v33412 v45158 v41907 v46393;v19948 v23792 v27953 v33413 v27954 v33414 \
      v41122 v41908 v23793 v44814 v33415 v45151 v33418 v45159 v41912 v46392;v19943 v23779 v279\
      46 v33388 v27938 v33378 v41123 v41909 v23786 v44808 v33405 v45143 v33397 v45133 v41910 v\
      46385;v19943 v23786 v27938 v33397 v27946 v33405 v41123 v41910 v23779 v44808 v33378 v4513\
      3 v33388 v45143 v41909 v46385;v19948 v23793 v27954 v33418 v27953 v33415 v41122 v41912 v2\
      3792 v44814 v33414 v45159 v33413 v45151 v41908 v46392;v20486 v23965 v29988 v34038 v2938\
      5 v33944 v41198 v41939 v32878 v44913 v41236 v45420 v39478 v45320 v46388 v46442;v20487 v2\
      3957 v29989 v34027 v29386 v33933 v41187 v41926 v32882 v44906 v41237 v45410 v39482 v4531\
      0 v46367 v46401;v20488 v23966 v29990 v34039 v29388 v33946 v41199 v41933 v32881 v44895 v4\
      1229 v45409 v39483 v45321 v46374 v46428;v20466 v23960 v29993 v34042 v29351 v33937 v4120\
      1 v41941 v32865 v44908 v41212 v45424 v39451 v45313 v46377 v46413;v20480 v23968 v29994 v3\
      4043 v29378 v33949 v41203 v41946 v32856 v44899 v41191 v45422 v39461 v45323 v46368 v46444\
      \x3bv20489 v23970 v29998 v34048 v29389 v33951 v41205 v41943 v32879 v44917 v41242 v45430 \
      v39479 v45327 v46389 v46423"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v19947/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove193 v23791/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove218 v27952/EN.Certificate.ReplayGluingRows.Block072.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v33412/EN.Certificate.ReplayGluingRows.Block072\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27952/EN.Certificate.ReplayGluingRows.\
    Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v33412/EN.Certificate.ReplayGlu\
    ingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41121/EN.Certificate.R\
    eplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v41907/EN.Certi\
    ficate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v23791/\
    EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    1 v44819/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove365 v33412/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove387 v45158/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove401 v33412/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove416 v45158/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove431 v41907/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v46393/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469;v19948/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v23792/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27953/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v33413/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v279\
    54/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    263 v33414/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove276 v41122/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove293 v41908/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove319 v23793/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove342 v44814/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove366 v33415/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v45151/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v33418/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v45159/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v41912/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v46392/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472;v1\
    9943/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve191 v23779/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove220 v27946/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove237 v33388/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove252 v27938/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove263 v33378/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41123/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v41909/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v23786/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v44808/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v33405/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v45143/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 \
    v33397/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move416 v45133/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove431 v41910/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove447 v46385/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove470;v19943/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove194 v23786/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27938/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v33397/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v27946/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v33405/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v41123/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v41910\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    7 v23779/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove342 v44808/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove366 v33378/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove387 v45133/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove401 v33388/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove416 v45143/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v41909/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v46385/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472;v19948/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v23793/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27954/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v334\
    18/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    252 v27953/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove264 v33415/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove276 v41122/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove295 v41912/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove317 v23792/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove343 v44814/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v33414/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v45159/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v33413/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v45151/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v41908/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v4\
    6392/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve470;v20486/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove200 v23965/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove224 v29988/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove242 v34038/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove255 v29385/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33944/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v41198/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v41939/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32878/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44913/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v41236/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 \
    v45420/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move406 v39478/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove420 v45320/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove434 v46388/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove454 v46442/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove475;v20487/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v23957/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v29989/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34027/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29386/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33933/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v41187\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    2 v41926/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove324 v32882/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove347 v44906/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove373 v41237/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove391 v45410/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove407 v39482/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45310/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v46367/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v46401/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v20488/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23966/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v299\
    90/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    242 v34039/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove255 v29388/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove268 v33946/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove279 v41199/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove302 v41933/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove324 v32881/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v44895/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v41229/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45409/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39483/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45321/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v4\
    6374/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve454 v46428/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove475;v20466/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove200 v23960/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove226 v29993/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove242 v34042/EN.Certificate.ReplayGluingRows.Block072.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29351/EN.Certificate.ReplayGluingRows.Block072.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33937/EN.Certificate.ReplayGluingRows.B\
    lock072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v41201/EN.Certificate.ReplayGlui\
    ngRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v41941/EN.Certificate.Re\
    playGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32865/EN.Certif\
    icate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44908/E\
    N.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 \
    v41212/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move391 v45424/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove406 v39451/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove420 v45313/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove435 v46377/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove455 v46413/EN.Certificate.ReplayGluingRows.Block072.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v20480/EN.Certificate.ReplayGluingRows.Block07\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23968/EN.Certificate.ReplayGluingRows\
    .Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v29994/EN.Certificate.ReplayGl\
    uingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v34043/EN.Certificate.\
    ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v29378/EN.Cert\
    ificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v33949\
    /EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    9 v41203/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove302 v41946/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove324 v32856/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove348 v44899/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove376 v41191/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove391 v45422/EN.Certificate.ReplayGluingRows.Block072.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39461/EN.Certificate.ReplayGluingRows.Block\
    072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45323/EN.Certificate.ReplayGluingRo\
    ws.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v46368/EN.Certificate.Replay\
    GluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v46444/EN.Certificat\
    e.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove475;v20489/EN.Ce\
    rtificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v239\
    70/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    224 v29998/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove242 v34048/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove255 v29389/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove268 v33951/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove279 v41205/EN.Certificate.ReplayGluingRows.Block072.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove302 v41943/EN.Certificate.ReplayGluingRows.Block072.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32879/EN.Certificate.ReplayGluingRows.Blo\
    ck072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v44917/EN.Certificate.ReplayGluing\
    Rows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v41242/EN.Certificate.Repl\
    ayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v45430/EN.Certific\
    ate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v39479/EN.\
    Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v4\
    5327/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve434 v46389/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove454 v46423/EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove475"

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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block072.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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

end EN.Certificate.ReplayGluingRows.Block072.Rows016From000
end
