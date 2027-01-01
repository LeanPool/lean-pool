/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows008From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v03156 v03402;v08349 v08920 v10444 v10764;v08363 v08934 v10458 v10778;v03185 v0343\
    1;v08391 v08969 v10472 v10792;v03168 v03414;v08384 v08962 v10465 v10785;v02602 v02893;v08251 v\
    09879 v08736 v10127;v02581 v02872;v08306 v09893 v08855 v10127;v02615 v02914;v08311 v09900 v088\
    62 v10134;v08282 v09886 v08778 v10134;v09812 v13040 v12599 v13224;v09875 v13040 v12663 v13224;\
    v09868 v13046 v12656 v13211;v09903 v13050 v12668 v13217;v09889 v13054 v12670 v13230;v02742 v03\
    004;v06378 v08882 v09701 v10173;v02755 v02983"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v03156/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove27 v03402/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove47;v08349/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove65 v08920/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove94 v10444/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10764/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v08363/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08934/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10458/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10778/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v03185/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v\
    03431/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove47;v08391/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove65 v08969/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove94 v10472/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove123 v10792/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove154;v03168/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove30 v03414/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50;v08384/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v08962/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10465/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10785/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v02602/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02893/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v\
    08251/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove69 v09879/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove98 v08736/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove125 v10127/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove157;v02581/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove9 v02872/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove35;v08306/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v09893/EN.Certificate.ReplayGluingRows.Block0\
    71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08855/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10127/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158;v02615/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02914/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08311/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v\
    09900/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove98 v08862/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove125 v10134/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove158;v08282/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove70 v09886/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove98 v08778/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove125 v10134/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v09812/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13040/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12599/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13224/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09875/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v130\
    40/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    103 v12663/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove130 v13224/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove162;v09868/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove73 v13046/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove102 v12656/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove130 v13211/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09903/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13050/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v12668/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13217/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09889/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v1305\
    4/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    04 v12670/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove130 v13230/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove161;v02742/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove24 v03004/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove43;v06378/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove76 v08882/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v09701/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v10173/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v02755/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24 v02983/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
    ";;;;;;;;;;;;;v17699 v17824 v19144 v19661 v19144 v19661 v21132 v21259 v32527 v32562 v3271\
      2 v32790 v32712 v32790 v33936 v33987;v17701 v17826 v19146 v19663 v19156 v19674 v21135 v2\
      1262 v32530 v32565 v32715 v32793 v32750 v32828 v33941 v33992;v08391 v08969 v10549 v10842\
      \x3bv17705 v17831 v19152 v19670 v19158 v19677 v21140 v21264 v32529 v32564 v32714 v32792 \
      v32739 v32817 v33939 v33990;v08384 v08962 v10500 v10809;v17704 v17830 v19151 v19669 v191\
      57 v19676 v21139 v21263 v32528 v32563 v32713 v32791 v32731 v32809 v33938 v33989;v05506 v\
      06419 v09632 v10234;v18084 v22227 v21859 v24238 v27611 v28655 v32212 v32710 v25744 v2832\
      8 v26435 v28394 v37049 v37258 v37077 v37336;v05499 v06412 v09620 v10222;v18092 v22228 v2\
      1868 v24238 v27612 v28656 v32211 v32709 v25765 v28325 v26447 v28391 v37045 v37254 v3707\
      3 v37332;v05534 v06454 v09653 v10241;v18097 v22231 v21874 v24242 v27617 v28662 v32219 v3\
      2718 v25770 v28327 v26452 v28393 v37046 v37256 v37074 v37334;v18095 v22234 v21871 v2424\
      2 v27614 v28659 v32214 v32713 v25759 v28329 v26441 v28395 v37050 v37260 v37078 v37338;v1\
      8299 v22397 v22272 v24366 v27646 v28721 v32278 v32788 v27566 v31675 v28379 v31717 v3880\
      4 v38963 v38847 v39054;v18309 v22397 v22283 v24366 v27636 v28710 v32266 v32775 v27575 v3\
      1675 v28389 v31717 v38802 v38961 v38845 v39052;v18308 v22398 v22282 v24365 v27647 v2872\
      2 v32277 v32787 v27557 v31653 v28369 v31702 v38799 v38958 v38842 v39049;v18314 v22401 v2\
      2289 v24371 v27652 v28728 v32285 v32796 v27577 v31661 v28392 v31710 v38801 v38960 v3884\
      4 v39051;v18312 v22403 v22286 v24372 v27649 v28725 v32280 v32791 v27580 v31679 v28395 v3\
      1719 v38806 v38965 v38849 v39056;v08236 v08665 v10361 v10643;v18453 v22523 v25739 v2654\
      3 v26087 v28170 v32615 v32747 v28462 v38257 v37038 v38797 v33332 v39185 v41139 v41171;v0\
      8269 v08707 v10321 v10587"

/-- Consecutive entries of Row013From000Witnesses, part 0. -/
noncomputable def Row013From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;v17699/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
    ves.\
    Part0001.maskMove193 v17824/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove211 v19144/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove234 v19661/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19144/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v19661/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v21132/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v21259/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32527/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v32562/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v\
    32712/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove366 v32790/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove381 v32712/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove397 v32790/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove412 v33936/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove425 v33987/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove442;v17701/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v17826/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v19146/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19663/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19156/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v19674/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    4 v21135/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove286 v21262/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove306 v32530/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove323 v32565/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove340 v32715/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove366 v32793/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32750/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v32828/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v33941/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33992/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441;v08391/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v0896\
    9/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    36 v10549/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove172 v10842/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove186;v17705/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove193 v17831/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove211 v19152/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove234 v19670/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19158/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v19677/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v21140/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v21264/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v32529/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v32\
    564/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e339 v32714/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove366 v32792/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove381 v32739/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove397 v32817/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove412 v33939/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33990/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441;v08384/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v08962/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v10500/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v10809/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v17704/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v1\
    7830/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve211 v19151/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove234 v19669/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove247 v19157/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove262 v19676/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove274 v21139/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v21263/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v32528/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v32563/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 v32713/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v32791/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32731/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 \
    v32809/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move412 v33938/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove424 v33989/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove441;v05506/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove51 v06419/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove108 v09632/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v10234/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v18084/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v22227/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v21859/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24238/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v27611/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    4 v28655/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove275 v32212/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove288 v32710/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove310 v25744/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove325 v28328/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove342 v26435/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v28394/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v37049/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v37258/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v37077/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37336/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v054\
    99/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    51 v06412/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove108 v09620/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove167 v10222/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove180;v18092/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove196 v22228/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove214 v21868/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24238/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v27612/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v28656/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v32211/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32709/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v25\
    765/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e325 v28325/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove342 v26447/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove367 v28391/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove382 v37045/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove401 v37254/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove413 v37073/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37332/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v05534/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06454/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09653/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v10241/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v1\
    8097/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve196 v22231/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove214 v21874/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove235 v24242/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove249 v27617/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove264 v28662/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v32219/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32718/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v25770/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28327/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v26452/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v28393/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 \
    v37046/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move401 v37256/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove413 v37074/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove427 v37334/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove443;v18095/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove196 v22234/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v21871/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24242/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v27614/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v28659/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v32214/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32713\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    0 v25759/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove325 v28329/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove342 v26441/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove368 v28395/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove382 v37050/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove401 v37260/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v37078/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37338/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v18299/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22397/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22272/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v243\
    66/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    250 v27646/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove265 v28721/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove276 v32278/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove289 v32788/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove311 v27566/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove326 v31675/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28379/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v31717/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38804/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v38963/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38847/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v3\
    9054/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve444"

/-- Consecutive entries of Row013From000Witnesses, part 1. -/
noncomputable def Row013From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18309/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove197 v22397/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove216 v22283/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove236 v24366/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove251 v27636/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28710/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32266/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v32775/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27575/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31675/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v28389/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 \
    v31717/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move384 v38802/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove403 v38961/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove414 v38845/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove429 v39052/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove444;v18308/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22398/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22282/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v24365/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v27647/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28722/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32277\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    9 v32787/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove311 v27557/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove326 v31653/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove343 v28369/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove369 v31702/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove383 v38799/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v38958/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38842/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v39049/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18314/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22401/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v222\
    89/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    236 v24371/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove250 v27652/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove265 v28728/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove276 v32285/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove289 v32796/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove311 v27577/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31661/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28392/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v31710/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38801/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v38960/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v3\
    8844/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve429 v39051/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove444;v18312/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove197 v22403/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove215 v22286/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove236 v24372/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v27649/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28725/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32280/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v32791/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27580/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31679/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 \
    v28395/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move369 v31719/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove385 v38806/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove403 v38965/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove414 v38849/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove429 v39056/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v08236/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08665/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v10361/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v10643/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v18453/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22523/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    9 v25739/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove240 v26543/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove258 v26087/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove269 v28170/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove282 v32615/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove299 v32747/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28462/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v38257/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v37038/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v38797/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v33332/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v391\
    85/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    420 v41139/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove435 v41171/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove450;v08269/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove78 v08707/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove135 v10321/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove170 v10587/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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

end EN.Certificate.ReplayGluingRows.Block071.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows008From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v17711 v17838 v19171 v19691 v19171 v19691 v21148 v21271 v32546 v32581 v32765 v32\
    843 v32765 v32843 v33969 v34020;v08437 v09027 v10563 v10856;v17713 v17841 v19182 v19704 v1917\
    3 v19694 v21153 v21273 v32542 v32577 v32761 v32839 v32742 v32820 v33965 v34016;v08430 v09020 v\
    10514 v10823;v17712 v17840 v19181 v19703 v19172 v19693 v21152 v21269 v32537 v32572 v32756 v328\
    34 v32734 v32812 v33959 v34010;v05590 v06517 v09674 v10255;v18086 v22237 v21861 v24245 v27612 \
    v28666 v32230 v32730 v25745 v28363 v26436 v28429 v37045 v37307 v37087 v37385;v05555 v06475 v09\
    633 v10235;v18099 v22244 v21876 v24245 v27620 v28674 v32222 v32721 v25766 v28351 v26448 v2841\
    7 v37049 v37291 v37077 v37369;v05639 v06580 v09693 v10267;v18108 v22252 v21887 v24255 v27622 v\
    28686 v32243 v32745 v25771 v28360 v26453 v28426 v37050 v37302 v37083 v37380;v18106 v22255 v218\
    84 v24255 v27623 v28683 v32238 v32740 v25760 v28365 v26442 v28431 v37046 v37309 v37088 v37387;\
    v18302 v22407 v22275 v24383 v27656 v28732 v32296 v32808 v27568 v31682 v28381 v31722 v38827 v39\
    023 v38870 v39114;v18323 v22407 v22299 v24383 v27639 v28713 v32269 v32778 v27583 v31682 v2839\
    8 v31722 v38824 v39018 v38867 v39109;v18317 v22414 v22292 v24375 v27663 v28740 v32288 v32799 v\
    27559 v31655 v28371 v31704 v38804 v39000 v38847 v39091;v18332 v22421 v22310 v24394 v27673 v287\
    52 v32309 v32823 v27590 v31663 v28407 v31712 v38820 v39013 v38863 v39104;v18330 v22423 v22307 \
    v24395 v27670 v28749 v32304 v32818 v27593 v31690 v28410 v31729 v38829 v39025 v38872 v39116;v08\
    243 v08721 v10382 v10713;v18454 v22532 v25748 v26553 v26086 v28176 v32622 v32754 v28460 v3826\
    7 v37039 v38808 v33312 v39143 v41134 v41181;v08293 v08798 v10335 v10615"

/-- Consecutive entries of Row014From000Witnesses, part 0. -/
noncomputable def Row014From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;v17711/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves\
    .Part0001.maskMove193 v17838/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove211 v19171/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove234 v19691/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19171/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v19691/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v21148/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v21271/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v32546/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v32581/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove339 \
    v32765/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move366 v32843/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove381 v32765/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove397 v32843/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove412 v33969/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove425 v34020/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove442;v08437/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09027/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10563/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v10856/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v17713/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v17841/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    3 v19182/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove234 v19704/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove247 v19173/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove262 v19694/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove274 v21153/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove286 v21273/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v32542/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32577/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v32761/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v32839/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32742/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v328\
    20/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    412 v33965/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove425 v34016/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove442;v08430/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove80 v09020/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove137 v10514/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove172 v10823/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v17712/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v17840/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v19181/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v19703/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19172/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v19\
    693/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e274 v21152/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove286 v21269/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove308 v32537/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove324 v32572/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove341 v32756/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove366 v32834/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32734/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v32812/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v33959/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v34010/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442;v05590/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v0\
    6517/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve108 v09674/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove167 v10255/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove180;v18086/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove196 v22237/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove214 v21861/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24245/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v27612/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v28666/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v32230/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32730/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v25745/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 \
    v28363/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move342 v26436/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove367 v28429/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove382 v37045/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove399 v37307/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove413 v37087/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37385/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v05555/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06475/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09633/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v10235/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v18099/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    6 v22244/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove214 v21876/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove235 v24245/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove249 v27620/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove264 v28674/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove275 v32222/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32721/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v25766/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28351/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v26448/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v28417/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v370\
    49/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    399 v37291/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove413 v37077/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove426 v37369/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove443;v05639/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove51 v06580/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove108 v09693/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v10267/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v18108/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v22252/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v21887/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24255/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v27\
    622/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e263 v28686/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove275 v32243/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove288 v32745/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove310 v25771/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove325 v28360/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove342 v26453/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v28426/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v37050/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v37302/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v37083/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v37380/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v\
    18106/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove196 v22255/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove214 v21884/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove235 v24255/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove248 v27623/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove263 v28683/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v32238/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32740/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v25760/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28365/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v26442/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v28431/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    2 v37046/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove399 v37309/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove413 v37088/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove427 v37387/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove443;v18302/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove197 v22407/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22275/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v24383/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v27656/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28732/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32296/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v328\
    08/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    311 v27568/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove326 v31682/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove343 v28381/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove369 v31722/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove383 v38827/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove403 v39023/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38870/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v39114/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18323/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22407/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v22299/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v2\
    4383/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve251 v27639/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove265 v28713/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove276 v32269/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove289 v32778/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove311 v27583/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31682/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v28398/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v31722/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v38824/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v39018/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38867/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 \
    v39109/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move444"

/-- Consecutive entries of Row014From000Witnesses, part 1. -/
noncomputable def Row014From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18317/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove197 v22414/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove215 v22292/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove236 v24375/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove250 v27663/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28740/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32288/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v32799/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27559/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31655/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28371\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    9 v31704/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove383 v38804/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove402 v39000/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove414 v38847/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove428 v39091/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove444;v18332/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22421/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22310/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v24394/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v27673/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28752/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v323\
    09/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    289 v32823/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove311 v27590/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove326 v31663/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove343 v28407/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove369 v31712/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove383 v38820/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v39013/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38863/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v39104/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18330/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22423/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v2\
    2307/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve236 v24395/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove250 v27670/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove265 v28749/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove276 v32304/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove289 v32818/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27593/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31690/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28410/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v31729/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38829/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v39025/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 \
    v38872/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move429 v39116/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove444;v08243/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove77 v08721/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove135 v10382/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove170 v10713/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v18454/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22532/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v25748/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v26553/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v26086/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v28176/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    2 v32622/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove299 v32754/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove317 v28460/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove335 v38267/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove359 v37039/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove373 v38808/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v33312/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v39143/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v41134/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436 v41181/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450;v08293/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v0879\
    8/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    35 v10335/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove170 v10615/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove185"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row014From000WitnessesChunk0 ++ Row014From000WitnessesChunk1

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
    ";;;;;;;;;;;;;;;v03239 v03485;v08477 v09087 v10577 v10870;v03181 v03427;v08464 v09074 v10570 v1\
    0863;v02686 v02990;v08265 v09921 v08743 v10153;v02670 v02969;v08323 v09935 v08876 v10167;v0270\
    7 v03011;v08328 v09942 v08883 v10174;v08287 v09928 v08785 v10160;v09847 v13081 v12638 v13310;v\
    09973 v13081 v12727 v13310;v09938 v13114 v12702 v13297;v10043 v13118 v12721 v13303;v10022 v131\
    24 v12732 v13316;v02679 v02983;v06238 v08707 v09661 v10107;v02700 v03004"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v03239/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove29 v03485/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove49;v08477/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove65 v09087/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove94 v10577/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10870/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v03181/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30 v03427/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50;v08464/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v09074/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10570/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    3 v10863/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove154;v02686/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove10 v02990/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove35;v08265/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove69 v09921/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove98 v08743/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10153/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v02670/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v02969/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08323/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v09935/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08876/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v101\
    67/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    157;v02707/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove10 v03011/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove35;v08328/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove70 v09942/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove98 v08883/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove125 v10174/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v08287/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v09928/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08785/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10160/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v09847/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13081/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v\
    12638/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove130 v13310/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove161;v09973/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove73 v13081/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove103 v12727/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove131 v13310/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v09938/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13114/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v12702/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13297/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v10043/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13118/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v1\
    2721/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve131 v13303/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove161;v10022/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove73 v13124/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove104 v12732/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove131 v13316/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove161;v02679/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24 v02983/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44;v06238/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v08707/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v09661/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v10107/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v027\
    00/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    24 v03004/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove44"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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

end EN.Certificate.ReplayGluingRows.Block071.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows016From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v17719 v17850 v19191 v19719 v19191 v19719 v21163 v21274 v32541 v32576 v32741 v\
    32819 v32741 v32819 v33963 v34014;v08464 v09074 v10528 v10822;v17717 v17848 v19190 v19718 v191\
    87 v19715 v21159 v21269 v32536 v32571 v32740 v32818 v32733 v32811 v33957 v34008;v05597 v06531 \
    v09694 v10265;v18089 v22238 v21865 v24248 v27614 v28670 v32234 v32735 v25746 v28343 v26437 v28\
    409 v37050 v37285 v37083 v37363;v05562 v06489 v09654 v10242;v18102 v22245 v21880 v24249 v2762\
    3 v28678 v32226 v32726 v25767 v28340 v26449 v28406 v37046 v37281 v37074 v37359;v05660 v06629 v\
    09721 v10272;v18117 v22257 v21901 v24265 v27627 v28704 v32261 v32770 v25772 v28342 v26454 v284\
    08 v37052 v37283 v37080 v37361;v18114 v22260 v21895 v24264 v27628 v28696 v32247 v32756 v25761 \
    v28344 v26442 v28410 v37054 v37287 v37084 v37365;v18305 v22408 v22279 v24387 v27659 v28736 v32\
    300 v32813 v27573 v31685 v28387 v31725 v38820 v38993 v38863 v39084;v18326 v22408 v22303 v2438\
    7 v27642 v28717 v32273 v32783 v27588 v31685 v28404 v31725 v38818 v38991 v38861 v39082;v18320 v\
    22415 v22296 v24378 v27666 v28744 v32292 v32804 v27564 v31657 v28377 v31706 v38801 v38988 v388\
    44 v39079;v18341 v22425 v22324 v24407 v27685 v28770 v32327 v32848 v27599 v31665 v28422 v31714 \
    v38817 v38990 v38860 v39081;v18338 v22427 v22318 v24408 v27677 v28762 v32313 v32834 v27608 v31\
    696 v28431 v31729 v38822 v38995 v38865 v39086;v08264 v08742 v10394 v10692;v18434 v22526 v2574\
    9 v26554 v26072 v28177 v32623 v32755 v28436 v38264 v37041 v38812 v33311 v39160 v41140 v41177;v\
    08327 v08882 v10349 v10601"

/-- Consecutive entries of Row016From000Witnesses, part 0. -/
noncomputable def Row016From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;v17719/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMov\
    es.Part0001.maskMove193 v17850/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove211 v19191/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove234 v19719/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19191/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v19719/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v21163/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v21274/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v32541/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v32576\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    9 v32741/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove366 v32819/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove381 v32741/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove397 v32819/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove412 v33963/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove425 v34014/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442;v08464/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v09074/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10528/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v10822/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v17717/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v1784\
    8/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    13 v19190/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove234 v19718/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove247 v19187/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove262 v19715/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove274 v21159/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove287 v21269/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v32536/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v32571/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v32740/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v32818/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v32733/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v32\
    811/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e412 v33957/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove425 v34008/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove442;v05597/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove51 v06531/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove108 v09694/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove166 v10265/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v18089/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v22238/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v21865/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24248/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v27614/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v2\
    8670/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve275 v32234/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove288 v32735/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove310 v25746/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove325 v28343/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove342 v26437/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v28409/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v37050/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v37285/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v37083/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37363/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v05562/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v\
    06489/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove108 v09654/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove166 v10242/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove179;v18102/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove196 v22245/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove214 v21880/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24249/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v27623/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v28678/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v32226/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32726/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v25767/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    5 v28340/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove342 v26449/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove367 v28406/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove382 v37046/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove400 v37281/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove413 v37074/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v37359/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v05660/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06629/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09721/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v10272/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v1811\
    7/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    96 v22257/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove214 v21901/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove235 v24265/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove248 v27627/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove263 v28704/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove275 v32261/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32770/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v25772/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28342/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v26454/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v28408/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v37\
    052/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e401 v37283/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove413 v37080/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove427 v37361/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove443;v18114/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove196 v22260/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove214 v21895/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24264/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v27628/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v28696/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v32247/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32756/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v\
    25761/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove325 v28344/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove342 v26442/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove368 v28410/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove382 v37054/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove398 v37287/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v37084/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37365/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v18305/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22408/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22279/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v24387/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    0 v27659/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove265 v28736/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove276 v32300/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove289 v32813/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove311 v27573/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove326 v31685/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28387/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v31725/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38820/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v38993/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38863/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v390\
    84/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    444;v18326/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove197 v22408/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove216 v22303/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove236 v24387/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove251 v27642/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove265 v28717/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32273/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v32783/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27588/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31685/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v28404/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v3\
    1725/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve384 v38818/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove403 v38991/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove414 v38861/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove429 v39082/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove444;v18320/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22415/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22296/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v24378/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v27666/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28744/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32292/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 \
    v32804/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move311 v27564/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove326 v31657/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove343 v28377/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove369 v31706/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove383 v38801/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v38988/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38844/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v39079/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444"

/-- Consecutive entries of Row016From000Witnesses, part 1. -/
noncomputable def Row016From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v18341/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22425/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22324\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
    6 v24407/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove250 v27685/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove265 v28770/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove276 v32327/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove289 v32848/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove311 v27599/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31665/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28422/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v31714/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38817/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v38990/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v388\
    60/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    429 v39081/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove444;v18338/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove197 v22427/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove215 v22318/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove236 v24408/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove250 v27677/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28762/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32313/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v32834/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27608/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31696/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v2\
    8431/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve369 v31729/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove385 v38822/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove403 v38995/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove414 v38865/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove429 v39086/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v08264/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v08742/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v10394/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v10692/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v18434/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v22526/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v\
    25749/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove240 v26554/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove258 v26072/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove269 v28177/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove282 v32623/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove299 v32755/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28436/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v38264/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v37041/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v38812/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v33311/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v39160/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    0 v41140/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove436 v41177/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove450;v08327/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove78 v08882/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove135 v10349/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove170 v10601/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
    ";;;;;;;;;;;;;;;;;v03152 v03398;v08457 v09067 v10521 v10815;v02746 v03008;v08237 v09830 v08666 \
    v10087;v02691 v02966;v08263 v09844 v08701 v10101;v02762 v02987;v08270 v09851 v08708 v10108;v08\
    242 v09837 v08673 v10094;v09833 v13093 v12620 v13271;v09959 v13097 v12700 v13278;v09924 v1307\
    9 v12688 v13257;v10008 v13086 v12693 v13264;v09994 v13102 v12707 v13285;v02593 v02886;v06343 v\
    08833 v09646 v10092;v02611 v02907"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v03152/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove29 v03398/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0000.maskMove49;v08457/EN.Certificate.ReplayGluingRows.Block07\
      1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09067/EN.Certificate.ReplayGluin\
      gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove94 v10521/EN.Certificat\
      e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v10815\
      /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move155;v02746/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove10 v03008/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove36;v08237/EN.Certificate.ReplayGluingRows.Block071.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v09830/EN.Certificate.ReplayGluingRows.Bl\
      ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08666/EN.Certificate.Replay\
      GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10087/EN.Cert\
      ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;\
      v02691/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove9 v02966/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove36;v08263/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove70 v09844/EN.Certificate.ReplayGluingRows.Block071.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v08701/EN.Certificate.ReplayGluingRow\
      s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10101/EN.Certificate.R\
      eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v02762/EN\
      .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e10 v02987/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove36;v08270/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove70 v09851/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove98 v08708/EN.Certificate.ReplayGluingRows.Block0\
      71.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v10108/EN.Certificate.ReplayGlu\
      ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157;v08242/EN.Certifi\
      cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v098\
      37/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove98 v08673/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove125 v10094/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove157;v09833/EN.Certificate.ReplayGluingRows.Block071.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13093/EN.Certificate.ReplayGluingRows\
      .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v12620/EN.Certificate.Re\
      playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v13271/EN.\
      Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      161;v09959/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove73 v13097/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove104 v12700/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13278/EN.Certificate.ReplayGluingRows.Bloc\
      k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09924/EN.Certificate.ReplayG\
      luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73 v13079/EN.Certif\
      icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v1\
      2688/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
      maskMove131 v13257/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0001.maskMove161;v10008/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0000.maskMove73 v13086/EN.Certificate.ReplayGluingRows.Block071.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v12693/EN.Certificate.ReplayGluingR\
      ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v13264/EN.Certificate\
      .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v09994/\
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove73 v13102/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove104 v12707/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0001.maskMove131 v13285/EN.Certificate.ReplayGluingRows.Block071.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove161;v02593/EN.Certificate.ReplayGluingRows.B\
      lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v02886/EN.Certificate.Repla\
      yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44;v06343/EN.Cert\
      ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v\
      08833/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove107 v09646/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0001.maskMove134 v10092/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove165;v02611/EN.Certificate.ReplayGluingRows.Block071\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24 v02907/EN.Certificate.ReplayGluing\
      Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove44"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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

end EN.Certificate.ReplayGluingRows.Block071.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows016From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v17716 v17847 v19186 v19714 v19186 v19714 v21158 v21267 v32535 v32570 v3273\
    2 v32810 v32732 v32810 v33956 v34007;v05604 v06538 v09701 v10273;v18087 v22240 v21862 v24246 v\
    27618 v28672 v32235 v32736 v25739 v28319 v26429 v28385 v37038 v37277 v37069 v37355;v05569 v064\
    96 v09661 v10243;v18100 v22247 v21877 v24247 v27625 v28680 v32227 v32727 v25749 v28316 v26432 \
    v28382 v37041 v37273 v37065 v37351;v05674 v06643 v09727 v10266;v18112 v22262 v21892 v24261 v27\
    633 v28707 v32263 v32772 v25750 v28318 v26434 v28384 v37042 v37275 v37066 v37353;v18110 v2226\
    7 v21889 v24260 v27630 v28698 v32248 v32757 v25748 v28320 v26430 v28386 v37039 v37279 v37070 v\
    37357;v18303 v22410 v22276 v24385 v27661 v28738 v32301 v32814 v27571 v31683 v28385 v31723 v388\
    13 v38984 v38856 v39075;v18324 v22411 v22300 v24386 v27644 v28719 v32274 v32784 v27586 v31684 \
    v28402 v31724 v38811 v38982 v38854 v39073;v18318 v22417 v22293 v24377 v27668 v28746 v32293 v32\
    805 v27562 v31656 v28375 v31705 v38800 v38979 v38843 v39070;v18336 v22429 v22315 v24404 v2768\
    8 v28773 v32329 v32850 v27597 v31664 v28420 v31713 v38810 v38981 v38853 v39072;v18334 v22433 v\
    22312 v24405 v27679 v28764 v32314 v32835 v27605 v31694 v28428 v31726 v38815 v38986 v38858 v390\
    77;v08250 v08735 v10388 v10671;v18455 v22536 v25752 v26556 v26089 v28179 v32625 v32757 v28458 \
    v38271 v37038 v38813 v33330 v39178 v41139 v41179;v08310 v08861 v10342 v10594"

/-- Consecutive entries of Row018From000Witnesses, part 0. -/
noncomputable def Row018From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v17716/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askM\
    oves.Part0001.maskMove193 v17847/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove211 v19186/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove234 v19714/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v19186/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove262 v19714/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v21158/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v21267/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v32535/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove322 v325\
    70/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    339 v32732/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove366 v32810/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove381 v32732/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove397 v32810/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove412 v33956/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove425 v34007/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442;v05604/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v06538/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove108 v09701/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v10273/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v18087/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v22\
    240/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e214 v21862/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove235 v24246/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove248 v27618/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove263 v28672/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove275 v32235/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32736/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v25739/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v28319/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v26429/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v28385/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v37038/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v\
    37277/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove413 v37069/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove427 v37355/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove443;v05569/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove51 v06496/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove108 v09661/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v10243/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v18100/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v22247/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v21877/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24247/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v27625/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 \
    v28680/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move275 v32227/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove288 v32727/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove310 v25749/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove325 v28316/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove342 v26432/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v28382/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v37041/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v37273/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v37065/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37351/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v05674\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    1 v06643/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove108 v09727/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove166 v10266/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove183;v18112/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove196 v22262/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove214 v21892/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24261/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v27633/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v28707/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v32263/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v32772/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v257\
    50/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    325 v28318/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove342 v26434/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove368 v28384/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove382 v37042/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove401 v37275/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove413 v37066/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37353/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v18110/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v22267/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v21889/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v24260/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v2\
    7630/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve264 v28698/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove275 v32248/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove288 v32757/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove310 v25748/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove325 v28320/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v26430/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v28386/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v37039/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v37279/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v37070/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v37357/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;\
    v18303/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move197 v22410/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove215 v22276/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove236 v24385/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove250 v27661/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove265 v28738/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32301/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v32814/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27571/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31683/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28385/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v31723\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    5 v38813/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove403 v38984/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove414 v38856/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove429 v39075/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove444;v18324/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove197 v22411/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v22300/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v24386/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v27644/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28719/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32274/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v327\
    84/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    311 v27586/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove326 v31684/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove344 v28402/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove369 v31724/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove385 v38811/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove403 v38982/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38854/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v39073/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18318/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22417/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22293/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v2\
    4377/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve250 v27668/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove265 v28746/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove276 v32293/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove289 v32805/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove311 v27562/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31656/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28375/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v31705/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v38800/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v38979/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38843/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 \
    v39070/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move444;v18336/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove197 v22429/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove215 v22315/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove236 v24404/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove250 v27688/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28773/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v32329/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v32850/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v27597/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v31664/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v28420\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    9 v31713/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove383 v38810/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove403 v38981/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove414 v38853/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove429 v39072/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove444;v18334/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v22433/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v22312/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v24405/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v27679/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v28764/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v323\
    14/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    289 v32835/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove311 v27605/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove326 v31694/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove343 v28428/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove369 v31726/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove385 v38815/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v38986/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38858/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v39077/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444"

/-- Consecutive entries of Row018From000Witnesses, part 1. -/
noncomputable def Row018From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v08250/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v08735/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v10\
    388/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e171 v10671/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove185;v18455/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove206 v22536/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove229 v25752/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove240 v26556/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove258 v26089/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v28179/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v32625/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v32757/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v28458/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v38271/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v\
    37038/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove374 v38813/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove391 v33330/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove408 v39178/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove420 v41139/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove437 v41179/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove451;v08310/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v08861/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v10342/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v10594/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
    ";;;;;;;;;;;;;;;;;;;v01374 v02151;v07014 v09760 v08543 v10034;v01311 v02067;v07021 v09766 v0856\
    2 v09999;v01390 v02183;v07028 v09776 v08569 v10020;v07034 v09787 v08549 v10041;v07218 v09947 v\
    12339 v12711;v07223 v09821 v12349 v12608;v07230 v09912 v12346 v12679;v07237 v09975 v12370 v127\
    29;v07243 v09961 v12357 v12718;v02523 v02776;v05469 v08334 v09604 v10048;v02548 v02755"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v01374/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove0 v02151/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove31;v07014/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove55 v09760/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08543/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10034/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v01311/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02067/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v07021/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v09766/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v0856\
    2/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    14 v09999/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove149;v01390/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove1 v02183/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove32;v07028/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove56 v09776/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove87 v08569/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10020/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v07034/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09787/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08549/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v10041/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v07218/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09\
    947/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e90 v12339/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove115 v12711/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove150;v07223/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove59 v09821/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove90 v12349/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove117 v12608/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v07230/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09912/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12346/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v12679/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v07237/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09975/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 \
    v12370/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move116 v12729/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove150;v07243/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove57 v09961/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove90 v12357/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove115 v12718/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v02523/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11 v02776/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v05469/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v08334/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v09604/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v10048/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v025\
    48/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    11 v02755/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove37"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block071.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows016From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v17653 v23482 v19017 v32128 v19017 v32128 v21090 v33333 v17767 v32054 v195\
    05 v32207 v19505 v32207 v21127 v33371;v07021 v09749 v08562 v09894;v17655 v23483 v19020 v32129 \
    v19023 v32130 v21092 v33321 v17770 v32043 v19509 v32180 v19512 v32193 v21112 v33359;v07028 v09\
    772 v08569 v09971;v17656 v23484 v19021 v32131 v19024 v32132 v21093 v33327 v17771 v32048 v1951\
    0 v32187 v19513 v32198 v21124 v33365;v17654 v23485 v19019 v32136 v19018 v32133 v21091 v33331 v\
    17768 v32052 v19507 v32205 v19506 v32202 v21128 v33369;v18938 v23526 v27465 v32331 v25982 v322\
    20 v31391 v39186 v22678 v38137 v28346 v38488 v26718 v38176 v31463 v39264;v18942 v23527 v27468 \
    v32332 v25987 v32211 v31397 v39181 v22682 v38139 v28351 v38490 v26727 v38164 v31466 v39259;v18\
    941 v23528 v27466 v32333 v25986 v32222 v31378 v39132 v22681 v38141 v28325 v38461 v26725 v3817\
    8 v31424 v39210;v18943 v23529 v27471 v32335 v25990 v32224 v31384 v39151 v22684 v38142 v28333 v\
    38474 v26726 v38179 v31441 v39229;v18939 v23530 v27470 v32340 v25983 v32225 v31392 v39177 v226\
    79 v38132 v28347 v38486 v26719 v38150 v31464 v39255;v05414 v09537 v06259 v09708;v16896 v22166 \
    v24856 v28472 v18439 v25768 v28450 v37051 v18612 v28272 v27290 v37215 v19514 v28357 v29101 v37\
    301;v05440 v09550 v06294 v09680"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v17653/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove198 v23482/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove217 v19017/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove237 v32128/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v19017/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v32128/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v21090/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v33333/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v17767/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v3\
    2054/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve345 v19505/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove370 v32207/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove386 v19505/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove404 v32207/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove415 v21127/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v33371/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445;v07021/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v09749/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v08562/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v09894/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v17655/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v\
    23483/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove218 v19020/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove237 v32129/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove252 v19023/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove266 v32130/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove277 v21092/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33321/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v17770/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v32043/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v19509/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v32180/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v19512/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    4 v32193/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove415 v21112/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove431 v33359/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove446;v07028/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove53 v09772/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove109 v08569/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v09971/EN.Certificate.ReplayGluingRows.Block0\
    71.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v17656/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v23484/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v19021/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v32131/EN.Cer\
    tificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v1902\
    4/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    66 v32132/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove277 v21093/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove291 v33327/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove313 v17771/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove328 v32048/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove346 v19510/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v32187/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v19513/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v32198/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v21124/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v33365/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446;v17\
    654/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e200 v23485/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove219 v19019/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove237 v32136/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove252 v19018/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove266 v32133/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove277 v21091/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33331/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v17768/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v32052/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v19507/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v32205/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v\
    19506/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove404 v32202/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove415 v21128/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove431 v33369/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove446;v18938/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove201 v23526/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27465/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v32331/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v25982/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v32220/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31391/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v39186/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    4 v22678/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove330 v38137/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove348 v28346/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove371 v38488/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove387 v26718/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove405 v38176/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v31463/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v39264/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447;v18942/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23527/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27468/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v323\
    32/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    254 v25987/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove267 v32211/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove279 v31397/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove295 v39181/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove314 v22682/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove330 v38139/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v28351/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38490/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26727/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v38164/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v31466/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v3\
    9259/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve447;v18941/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove202 v23528/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove221 v27466/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove238 v32333/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove254 v25986/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v32222/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31378/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v39132/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v22681/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v38141/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v28325/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 \
    v38461/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move387 v26725/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove405 v38178/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove416 v31424/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove432 v39210/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove447;v18943/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v23529/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v27471/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v32335/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v25990/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v32224/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31384\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    5 v39151/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove314 v22684/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove331 v38142/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove349 v28333/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove371 v38474/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove387 v26726/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v38179/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v31441/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v39229/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447;v18939/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23530/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v274\
    70/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    238 v32340/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove254 v25983/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove267 v32225/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove279 v31392/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove295 v39177/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove314 v22679/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v38132/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v28347/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38486/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26719/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v38150/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v3\
    1464/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve432 v39255/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove447;v05414/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove81 v09537/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove139 v06259/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove173 v09708/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove188;v16896/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v22166/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v24856/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v28472/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v18439/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v25768/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v\
    28450/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove300 v37051/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove318 v18612/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove336 v28272/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove362 v27290/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove376 v37215/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v19514/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v28357/EN.Certificate.ReplayGluingRows.\
    Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v29101/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v37301/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452;v05440/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09550/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 \
    v06294/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move173 v09680/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove188"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
    ";;;;;;;;;;;;;;;;;;;;;v01295 v02051;v07047 v09748 v08635 v09880;v01353 v02130;v07061 v0975\
      6 v08642 v09887;v07068 v09755 v08588 v09901;v07230 v09870 v12346 v12658;v07229 v09807 v1\
      2342 v12594;v07254 v09863 v12379 v12651;v07266 v09898 v12402 v12666;v07272 v09884 v1238\
      4 v12665;v02531 v02703;v05475 v08329 v09571 v09943;v02543 v02682"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01295/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove0 v02051/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove31;v07047/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove55 v09748/EN.Certificate.ReplayGluingRows.Block071.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v08635/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09880/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v01353/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02130/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v07061/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09756/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08\
    642/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e113 v09887/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove149;v07068/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove55 v09755/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove88 v08588/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove113 v09901/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove149;v07230/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09870/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12346/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v12658/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v07229/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09807/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12342/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    7 v12594/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove150;v07254/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove59 v09863/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove90 v12379/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove117 v12651/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove150;v07266/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09898/EN.Certificate.ReplayGluingRows.Block071\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12402/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12666/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v07272/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v09884/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12384/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v1\
    2665/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve150;v02531/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove12 v02703/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove38;v05475/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove61 v08329/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove92 v09571/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove120 v09943/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v02543/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02682/EN.Certificate.ReplayGluingRow\
    s.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block071.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block071.Rows016From000

open EN.Certificate.ReplayGluingRows.Block071
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v17662 v23488 v19041 v32138 v19041 v32138 v21092 v33317 v17782 v32040 v1\
    9538 v32176 v19538 v32176 v21109 v33355;v07061 v09782 v08642 v09957;v17664 v23490 v19045 v3214\
    3 v19042 v32139 v21094 v33318 v17783 v32041 v19542 v32183 v19539 v32177 v21111 v33356;v17659 v\
    23491 v19036 v32147 v19027 v32140 v21094 v33320 v17775 v32042 v19527 v32192 v19517 v32178 v211\
    14 v33358;v18941 v23528 v27467 v32334 v25985 v32221 v31394 v39166 v22681 v38141 v28349 v38479 \
    v26722 v38168 v31448 v39244;v18955 v23528 v27483 v32334 v26008 v32212 v31397 v39164 v22698 v38\
    141 v28363 v38479 v26757 v38166 v31451 v39242;v18954 v23534 v27475 v32342 v26007 v32230 v3137\
    8 v39127 v22697 v38139 v28328 v38458 v26755 v38164 v31421 v39205;v18957 v23536 v27486 v32349 v\
    26011 v32232 v31387 v39146 v22701 v38140 v28336 v38471 v26756 v38165 v31438 v39224;v18946 v235\
    37 v27485 v32353 v25993 v32233 v31395 v39163 v22687 v38135 v28354 v38478 v26731 v38153 v31449 \
    v39241;v05447 v09570 v06287 v09721;v16902 v22167 v24863 v28473 v18445 v25772 v28453 v37052 v18\
    619 v28273 v27295 v37216 v19519 v28342 v29105 v37283;v05488 v09562 v06392 v09694"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v17662/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove198 v23488/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove217 v19041/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v32138/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v19041/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v32138/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v21092/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33317/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v17782/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 \
    v32040/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move345 v19538/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove370 v32176/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove386 v19538/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove404 v32176/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove415 v21109/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v33355/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445;v07061/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v09782/EN.Certificate.ReplayGlu\
    ingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v08642/EN.Certificate.R\
    eplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v09957/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v17664/\
    EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    8 v23490/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove217 v19045/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove237 v32143/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove253 v19042/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove266 v32139/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove277 v21094/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v33318/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v17783/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v32041/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v19542/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v32183/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v195\
    39/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    404 v32177/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove415 v21111/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove430 v33356/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove445;v17659/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove200 v23491/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove219 v19036/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v32147/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v19027/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v32140/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v21094/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v33320/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v1\
    7775/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve329 v32042/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove347 v19527/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove370 v32192/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove386 v19517/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove404 v32178/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v21114/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v33358/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445;v18941/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23528/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27467/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v32334/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 \
    v25985/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move267 v32221/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove279 v31394/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove295 v39166/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove314 v22681/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove330 v38141/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v28349/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38479/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26722/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v38168/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v31448/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v39244\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    7;v18955/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove201 v23528/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove222 v27483/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove238 v32334/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove255 v26008/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove267 v32212/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31397/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v39164/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v22698/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v38141/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v28363/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v384\
    79/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    388 v26757/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove405 v38166/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove416 v31451/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove432 v39242/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove447;v18954/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove201 v23534/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27475/EN.Certificate.ReplayGluingRows.Blo\
    ck071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v32342/EN.Certificate.ReplayGluing\
    Rows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v26007/EN.Certificate.Repl\
    ayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v32230/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31378/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v3\
    9127/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve314 v22697/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove330 v38139/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove351 v28328/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove371 v38458/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove387 v26755/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v38164/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v31421/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v39205/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447;v18957/EN.Certificate.Re\
    playGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v23536/EN.Certif\
    icate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27486/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 \
    v32349/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move254 v26011/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove267 v32232/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove279 v31387/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove295 v39146/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove314 v22701/EN.Certificate.ReplayGluingRows.Block071.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v38140/EN.Certificate.ReplayGluingRows.Block07\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v28336/EN.Certificate.ReplayGluingRows\
    .Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v38471/EN.Certificate.ReplayGl\
    uingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v26756/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v38165/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v31438\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    2 v39224/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove447;v18946/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove201 v23537/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove220 v27485/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove238 v32353/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove254 v25993/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v32233/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v31395/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v39163/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v22687/EN.Certificat\
    e.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v38135/EN.Ce\
    rtificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v283\
    54/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    371 v38478/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove387 v26731/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove405 v38153/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove416 v31449/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove432 v39241/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove447;v05447/EN.Certificate.ReplayGluingRows.Block071.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09570/EN.Certificate.ReplayGluingRows.Bloc\
    k071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v06287/EN.Certificate.ReplayGluingR\
    ows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v09721/EN.Certificate.Repla\
    yGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v16902/EN.Certifica\
    te.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v22167/EN.C\
    ertificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v24\
    863/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e241 v28473/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove259 v18445/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove270 v25772/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove283 v28453/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove300 v37052/EN.Certificate.ReplayGluingRows.Block071.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove318 v18619/EN.Certificate.ReplayGluingRows.Block071.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v28273/EN.Certificate.ReplayGluingRows.Bl\
    ock071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove362 v27295/EN.Certificate.ReplayGluin\
    gRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v37216/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v19519/EN.Certifi\
    cate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v28342/EN\
    .Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v\
    29105/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove438 v37283/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove452;v05488/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove82 v09562/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove138 v06392/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove173 v09694/EN.Certificate.ReplayGluingRows.Block071.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove188"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template47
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template46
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template48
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template50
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template49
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
    ";;;;;;;;;;;;;;;;;;;;;;;v01432 v02262;v07081 v09790 v08655 v09964;v07088 v09779 v08595 v09978;v\
    07237 v09968 v12370 v12725;v07236 v09842 v12366 v12633;v07266 v09933 v12402 v12697;v07283 v100\
    38 v12441 v12719;v07289 v10017 v12418 v12730;v02551 v02758;v05433 v08271 v09531 v09852;v02537 \
    v02742"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v01432/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove0 v02262/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove31;v07081/EN.Certificate.ReplayGluingRows.Block071.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove55 v09790/EN.Certificate.ReplayGluingRows.Block071.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v08655/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09964/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149;v07088/EN.Certificate.Replay\
    GluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v09779/EN.Certificate\
    .ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v08595/EN.Cert\
    ificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v09978\
    /EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove14\
    9;v07237/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove57 v09968/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove90 v12370/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove115 v12725/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove150;v07236/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove59 v09842/EN.Certificate.ReplayGluingRows.Block071.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12366/EN.Certificate.ReplayGluingRows.Block071.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12633/EN.Certificate.ReplayGluingRows.B\
    lock071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v07266/EN.Certificate.ReplayGlui\
    ngRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v09933/EN.Certificate.Rep\
    layGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v12402/EN.Certific\
    ate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v12697/EN.\
    Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v0\
    7283/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve59 v10038/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove90 v12441/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove117 v12719/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove151;v07289/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove59 v10017/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove90 v12418/EN.Certificate.ReplayGluingRows.Block071.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v12730/EN.Certificate.ReplayGluingRows.Block\
    071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v02551/EN.Certificate.ReplayGluingRo\
    ws.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02758/EN.Certificate.ReplayG\
    luingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v05433/EN.Certificate.\
    ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v08271/EN.Certi\
    ficate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v09531/E\
    N.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 \
    v09852/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move152;v02537/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove13 v02742/EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove37"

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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block071.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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

end EN.Certificate.ReplayGluingRows.Block071.Rows016From000
end
