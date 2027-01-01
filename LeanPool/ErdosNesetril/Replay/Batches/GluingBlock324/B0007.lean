/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P024

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows048From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 050 starting at column 000. -/
noncomputable def Row050From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03899 v06052;v03906 v06038;v05433 v09563;v0\
    5440 v09550;v05447 v09570;v05414 v09537;v05419 v09516;v05096 v08583;v05089 v08557;v05068 v0861\
    7;v05103 v08631;v05075 v08603;v08271 v10004;v08264 v09920;v08257 v09997;v08231 v09983;v08250 v\
    09878;v08236 v09829;v04240 v06320;v04230 v06285;v04211 v06383;v04235 v06243;v04218 v06348;v062\
    80 v09727;v06294 v09680;v06287 v09721;v06259 v09708;v06273 v09653;v06217 v09640;v05852 v08790;\
    v05842 v08748;v05823 v08888;v05859 v08853;v05847 v08699;v05830 v08825;v08756 v10199;v08742 v10\
    152;v08749 v10193;v08714 v10180;v08735 v10126;v08728 v10099;v08665 v10086;v01055;v01040;v01000"

/-- The serialization and relabeling witnesses for row 050 from column 000. -/
noncomputable def Row050From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03899/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove238 v06052/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove534;v03906/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove239 v06038/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove535;v05433/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove240 v095\
    63/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    536;v05440/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove240 v09550/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove537;v05447/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove240 v09570/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove536;v05414/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove240 v09537/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove536;v05419/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove241 v09516/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove536;v05096/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove246 v08583/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove542;v05089/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove246 v0\
    8557/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve542;v05068/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove246 v08617/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove542;v05103/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove246 v08631/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove542;v05075/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove246 v08603/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove542;v08271/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove249 v10004/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v08264/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove249 v09920/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v08257/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove249 \
    v09997/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move547;v08231/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove249 v09983/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove547;v08250/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove249 v09878/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove547;v08236/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove250 v09829/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v04240/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove258 v06320/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove560;v04230/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove260 v06285/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove560;v04211\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove25\
    8 v06383/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove560;v04235/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove261 v06243/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove560;v04218/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove258 v06348/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove560;v06280/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09727/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove563;v06294/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09680/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove563;v06287/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09721/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove564;v062\
    59/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    266 v09708/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove563;v06273/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove266 v09653/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove564;v06217/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove266 v09640/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove563;v05852/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove287 v08790/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v05842/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove289 v08748/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v05823/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove287 v08888/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v0\
    5859/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve287 v08853/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove577;v05847/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove290 v08699/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove577;v05830/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove287 v08825/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v08756/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10199/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove580;v08742/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10152/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove580;v08749/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10193/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove581;\
    v08714/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move295 v10180/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove580;v08735/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove295 v10126/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove580;v08728/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove295 v10099/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove581;v08665/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10086/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove580;v01055/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove16;v01040/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v01000/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove16"

/-- The block column at an offset from column 000 in row 050. -/
noncomputable def Row050From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 050 from column 000. -/
abbrev Row050From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 50) (Row050From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row050From000Witnesses[j.val]?.getD []) (Row050From000[j.val]?.getD ([], [])).1 = true

theorem Row050From000Slice0Cell0 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template189
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell1 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template189
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell2 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell3 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell4 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell5 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell6 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell7 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell8 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell9 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell10 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell11 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell12 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell13 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell14 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0Cell15 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (0 : Fin ((45 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice0 : ∀ j : Fin (indexSliceWidth 45 (0 : Fin ((45 + 15) / 16))),
    Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice (0 : Fin ((45 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row050From000Slice0Cell0
  · exact Row050From000Slice0Cell1
  · exact Row050From000Slice0Cell2
  · exact Row050From000Slice0Cell3
  · exact Row050From000Slice0Cell4
  · exact Row050From000Slice0Cell5
  · exact Row050From000Slice0Cell6
  · exact Row050From000Slice0Cell7
  · exact Row050From000Slice0Cell8
  · exact Row050From000Slice0Cell9
  · exact Row050From000Slice0Cell10
  · exact Row050From000Slice0Cell11
  · exact Row050From000Slice0Cell12
  · exact Row050From000Slice0Cell13
  · exact Row050From000Slice0Cell14
  · exact Row050From000Slice0Cell15

theorem Row050From000Slice1Cell0 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell1 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell2 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell3 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell4 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell5 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell6 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell7 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell8 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell9 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell10 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell11 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell12 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell13 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell14 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1Cell15 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (1 : Fin ((45 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice1 : ∀ j : Fin (indexSliceWidth 45 (1 : Fin ((45 + 15) / 16))),
    Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice (1 : Fin ((45 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row050From000Slice1Cell0
  · exact Row050From000Slice1Cell1
  · exact Row050From000Slice1Cell2
  · exact Row050From000Slice1Cell3
  · exact Row050From000Slice1Cell4
  · exact Row050From000Slice1Cell5
  · exact Row050From000Slice1Cell6
  · exact Row050From000Slice1Cell7
  · exact Row050From000Slice1Cell8
  · exact Row050From000Slice1Cell9
  · exact Row050From000Slice1Cell10
  · exact Row050From000Slice1Cell11
  · exact Row050From000Slice1Cell12
  · exact Row050From000Slice1Cell13
  · exact Row050From000Slice1Cell14
  · exact Row050From000Slice1Cell15

theorem Row050From000Slice2Cell0 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell1 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell2 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell3 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell4 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell5 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell6 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell7 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell8 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell9 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell10 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell11 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2Cell12 : Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice
    (2 : Fin ((45 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 50) (Row050From000Column (indexAfter
    (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row050From000Witnesses[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row050From000[(indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row050From000Slice2 : ∀ j : Fin (indexSliceWidth 45 (2 : Fin ((45 + 15) / 16))),
    Row050From000Claim (indexAfter (n := 95) 50 (indexFromSlice (2 : Fin ((45 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row050From000Slice2Cell0
  · exact Row050From000Slice2Cell1
  · exact Row050From000Slice2Cell2
  · exact Row050From000Slice2Cell3
  · exact Row050From000Slice2Cell4
  · exact Row050From000Slice2Cell5
  · exact Row050From000Slice2Cell6
  · exact Row050From000Slice2Cell7
  · exact Row050From000Slice2Cell8
  · exact Row050From000Slice2Cell9
  · exact Row050From000Slice2Cell10
  · exact Row050From000Slice2Cell11
  · exact Row050From000Slice2Cell12

theorem Row050From000Tail : ∀ j : Fin 45, Row050From000Claim (indexAfter (n := 95) 50 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row050From000Slice0
  · exact Row050From000Slice1
  · exact Row050From000Slice2

theorem Row050From000Check : ∀ j : Fin 95, 50 ≤ j.val + 0 → Row050From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 50) Row050From000Tail j hupper


theorem Row050From000OK (j : Fin 95) (hupper : 50 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 50).val] = some F ∧
      decodeFlag root block.flags[(Row050From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row050From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row050From000Check j hupper)



/-- The pattern keys and flag relabelings for row 051 starting at column 000. -/
noncomputable def Row051From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03931 v06032;v05457 v09589;v05464 v09\
      555;v05463 v09596;v05426 v09544;v05425 v09523;v05159 v08590;v05152 v08564;v05082 v08624;\
      v05166 v08637;v05117 v08610;v08293 v10025;v08286 v09927;v08288 v10018;v08243 v09990;v082\
      81 v09885;v08241 v09836;v04252 v06313;v04239 v06278;v04224 v06369;v04239 v06236;v04224 v\
      06341;v06315 v09740;v06329 v09687;v06322 v09726;v06266 v09715;v06308 v09660;v06224 v0964\
      7;v05871 v08797;v05851 v08755;v05836 v08895;v05876 v08860;v05851 v08706;v05836 v08832;v0\
      8798 v10212;v08784 v10159;v08791 v10198;v08721 v10187;v08777 v10133;v08770 v10106;v0867\
      2 v10093;v01095;v01053;v01021"

/-- The serialization and relabeling witnesses for row 051 from column 000. -/
noncomputable def Row051From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03931/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove238 v06032/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove534;v05457/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove241 v09589/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove536;v05464/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove240 v09\
    555/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMov\
    e537;v05463/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001\
    .maskMove241 v09596/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0004.maskMove536;v05426/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0001.maskMove240 v09544/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0004.maskMove536;v05425/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0001.maskMove241 v09523/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove536;v05159/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove246 v08590/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove542;v05152/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove246 v08564/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove542;v05082/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove246 v\
    08624/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskM\
    ove542;v05166/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    01.maskMove246 v08637/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0004.maskMove543;v05117/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0001.maskMove246 v08610/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0004.maskMove542;v08293/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0001.maskMove250 v10025/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v08286/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove250 v09927/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v08288/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove249 v10018/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v08243/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove24\
    9 v09990/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove547;v08281/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove250 v09885/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove547;v08241/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove250 v09836/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove547;v04252/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove260 v06313/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove560;v04239/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove260 v06278/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove560;v04224/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove258 v06369/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove560;v042\
    39/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    261 v06236/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove560;v04224/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove259 v06341/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove560;v06315/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove266 v09740/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove564;v06329/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09687/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove563;v06322/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09726/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove564;v06266/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09715/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove563;v0\
    6308/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve266 v09660/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove564;v06224/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove266 v09647/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove563;v05871/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove289 v08797/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v05851/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove289 v08755/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v05836/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove287 v08895/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v05876/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove287 v08860/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;\
    v05851/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move290 v08706/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove577;v05836/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove288 v08832/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove577;v08798/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove295 v10212/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove581;v08784/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10159/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove580;v08791/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10198/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove581;v08721/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10187\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove58\
    0;v08777/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove295 v10133/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove580;v08770/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove295 v10106/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove581;v08672/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove295 v10093/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove580;v01095/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v01053/EN.Certificate.ReplayGluingRow\
    s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v01021/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove16"

/-- The block column at an offset from column 000 in row 051. -/
noncomputable def Row051From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 051 from column 000. -/
abbrev Row051From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 51) (Row051From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row051From000Witnesses[j.val]?.getD []) (Row051From000[j.val]?.getD ([], [])).1 = true

theorem Row051From000Slice0Cell0 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template189
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell1 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell2 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell3 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell4 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell5 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell6 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell7 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell8 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell9 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell10 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell11 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell12 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell13 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell14 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0Cell15 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (0 : Fin ((44 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice0 : ∀ j : Fin (indexSliceWidth 44 (0 : Fin ((44 + 15) / 16))),
    Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice (0 : Fin ((44 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row051From000Slice0Cell0
  · exact Row051From000Slice0Cell1
  · exact Row051From000Slice0Cell2
  · exact Row051From000Slice0Cell3
  · exact Row051From000Slice0Cell4
  · exact Row051From000Slice0Cell5
  · exact Row051From000Slice0Cell6
  · exact Row051From000Slice0Cell7
  · exact Row051From000Slice0Cell8
  · exact Row051From000Slice0Cell9
  · exact Row051From000Slice0Cell10
  · exact Row051From000Slice0Cell11
  · exact Row051From000Slice0Cell12
  · exact Row051From000Slice0Cell13
  · exact Row051From000Slice0Cell14
  · exact Row051From000Slice0Cell15

theorem Row051From000Slice1Cell0 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell1 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell2 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell3 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell4 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell5 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell6 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell7 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell8 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell9 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell10 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell11 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell12 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell13 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell14 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1Cell15 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (1 : Fin ((44 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice1 : ∀ j : Fin (indexSliceWidth 44 (1 : Fin ((44 + 15) / 16))),
    Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice (1 : Fin ((44 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row051From000Slice1Cell0
  · exact Row051From000Slice1Cell1
  · exact Row051From000Slice1Cell2
  · exact Row051From000Slice1Cell3
  · exact Row051From000Slice1Cell4
  · exact Row051From000Slice1Cell5
  · exact Row051From000Slice1Cell6
  · exact Row051From000Slice1Cell7
  · exact Row051From000Slice1Cell8
  · exact Row051From000Slice1Cell9
  · exact Row051From000Slice1Cell10
  · exact Row051From000Slice1Cell11
  · exact Row051From000Slice1Cell12
  · exact Row051From000Slice1Cell13
  · exact Row051From000Slice1Cell14
  · exact Row051From000Slice1Cell15

theorem Row051From000Slice2Cell0 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2Cell1 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2Cell2 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2Cell3 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2Cell4 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2Cell5 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2Cell6 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2Cell7 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2Cell8 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2Cell9 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2Cell10 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2Cell11 : Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice
    (2 : Fin ((44 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 51) (Row051From000Column (indexAfter
    (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row051From000Witnesses[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row051From000[(indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row051From000Slice2 : ∀ j : Fin (indexSliceWidth 44 (2 : Fin ((44 + 15) / 16))),
    Row051From000Claim (indexAfter (n := 95) 51 (indexFromSlice (2 : Fin ((44 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row051From000Slice2Cell0
  · exact Row051From000Slice2Cell1
  · exact Row051From000Slice2Cell2
  · exact Row051From000Slice2Cell3
  · exact Row051From000Slice2Cell4
  · exact Row051From000Slice2Cell5
  · exact Row051From000Slice2Cell6
  · exact Row051From000Slice2Cell7
  · exact Row051From000Slice2Cell8
  · exact Row051From000Slice2Cell9
  · exact Row051From000Slice2Cell10
  · exact Row051From000Slice2Cell11

theorem Row051From000Tail : ∀ j : Fin 44, Row051From000Claim (indexAfter (n := 95) 51 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row051From000Slice0
  · exact Row051From000Slice1
  · exact Row051From000Slice2

theorem Row051From000Check : ∀ j : Fin 95, 51 ≤ j.val + 0 → Row051From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 51) Row051From000Tail j hupper


theorem Row051From000OK (j : Fin 95) (hupper : 51 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 51).val] = some F ∧
      decodeFlag root block.flags[(Row051From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row051From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row051From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows048From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 052 starting at column 000. -/
noncomputable def Row052From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07569 v12801;v07576 v12765;v07593 v12811;\
    v07580 v12805;v07587 v12770;v09604 v12819;v09571 v12810;v09531 v12778;v09597 v12778;v09590 v12\
    823;v10313 v13572;v10287 v13478;v10353 v13577;v10325 v13543;v10346 v13496;v10332 v13584;v0756\
    6 v10309;v07573 v10315;v07584 v10335;v07573 v10283;v07584 v10328;v10357 v13521;v10364 v13554;v\
    10370 v13528;v10324 v13540;v10363 v13467;v10291 v13487;v12797 v13567;v12760 v13527;v12771 v135\
    93;v12813 v13586;v12760 v13473;v12771 v13579;v13525 v14636;v13471 v14620;v13565 v14640;v13537 \
    v14647;v13551 v14631;v13558 v14617;v13489 v14624;v02516;v02527;v02546"

/-- The serialization and relabeling witnesses for row 052 from column 000. -/
noncomputable def Row052From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07569/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove242 v12801/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove538;v07576/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove243 v12765/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove539;v07593/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove242 v1\
    2811/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve538;v07580/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove244 v12805/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove540;v07587/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove243 v12770/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove541;v09604/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove248 v12819/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove546;v09571/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove247 v12810/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove544;v09531/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove248 v12778/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove544;v09597/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove247 \
    v12778/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move545;v09590/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove248 v12823/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove546;v10313/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove252 v13572/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove548;v10287/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove252 v13478/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove548;v10353/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove252 v13577/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove549;v10325/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove252 v13543/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove549;v10346\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove25\
    2 v13496/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove549;v10332/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove252 v13584/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove548;v07566/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove264 v10309/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove561;v07573/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove264 v10315/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove562;v07584/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove264 v10335/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove561;v07573/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove265 v10283/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove561;v075\
    84/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    265 v10328/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove561;v10357/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove268 v13521/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove566;v10364/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove267 v13554/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove566;v10370/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove268 v13528/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove566;v10324/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove267 v13540/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove566;v10363/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove268 v13467/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove566;v1\
    0291/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve268 v13487/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove565;v12797/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove293 v13567/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove579;v12760/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove293 v13527/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove579;v12771/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove291 v13593/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;v12813/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove293 v13586/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;v12760/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove294 v13473/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;\
    v12771/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move292 v13579/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove579;v13525/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove296 v14636/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove589;v13471/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove296 v14620/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove583;v13565/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove296 v14640/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove590;v13537/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove297 v14647/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove585;v13551/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove296 v14631\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove58\
    4;v13558/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove296 v14617/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove589;v13489/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove297 v14624/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove587;v02516/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0000.maskMove25;v02527/EN.Certificate.ReplayGluingRows.Block324.Share\
    dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove27;v02546/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove21"

/-- The block column at an offset from column 000 in row 052. -/
noncomputable def Row052From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 052 from column 000. -/
abbrev Row052From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 52) (Row052From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row052From000Witnesses[j.val]?.getD []) (Row052From000[j.val]?.getD ([], [])).1 = true

theorem Row052From000Slice0Cell0 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell1 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell2 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell3 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell4 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell5 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell6 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell7 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell8 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell9 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell10 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell11 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell12 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell13 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell14 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0Cell15 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (0 : Fin ((43 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice0 : ∀ j : Fin (indexSliceWidth 43 (0 : Fin ((43 + 15) / 16))),
    Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice (0 : Fin ((43 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row052From000Slice0Cell0
  · exact Row052From000Slice0Cell1
  · exact Row052From000Slice0Cell2
  · exact Row052From000Slice0Cell3
  · exact Row052From000Slice0Cell4
  · exact Row052From000Slice0Cell5
  · exact Row052From000Slice0Cell6
  · exact Row052From000Slice0Cell7
  · exact Row052From000Slice0Cell8
  · exact Row052From000Slice0Cell9
  · exact Row052From000Slice0Cell10
  · exact Row052From000Slice0Cell11
  · exact Row052From000Slice0Cell12
  · exact Row052From000Slice0Cell13
  · exact Row052From000Slice0Cell14
  · exact Row052From000Slice0Cell15

theorem Row052From000Slice1Cell0 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell1 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell2 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell3 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell4 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell5 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell6 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell7 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell8 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell9 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell10 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell11 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell12 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell13 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell14 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1Cell15 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (1 : Fin ((43 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice1 : ∀ j : Fin (indexSliceWidth 43 (1 : Fin ((43 + 15) / 16))),
    Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice (1 : Fin ((43 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row052From000Slice1Cell0
  · exact Row052From000Slice1Cell1
  · exact Row052From000Slice1Cell2
  · exact Row052From000Slice1Cell3
  · exact Row052From000Slice1Cell4
  · exact Row052From000Slice1Cell5
  · exact Row052From000Slice1Cell6
  · exact Row052From000Slice1Cell7
  · exact Row052From000Slice1Cell8
  · exact Row052From000Slice1Cell9
  · exact Row052From000Slice1Cell10
  · exact Row052From000Slice1Cell11
  · exact Row052From000Slice1Cell12
  · exact Row052From000Slice1Cell13
  · exact Row052From000Slice1Cell14
  · exact Row052From000Slice1Cell15

theorem Row052From000Slice2Cell0 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (2 : Fin ((43 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice2Cell1 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (2 : Fin ((43 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice2Cell2 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (2 : Fin ((43 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice2Cell3 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (2 : Fin ((43 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice2Cell4 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (2 : Fin ((43 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice2Cell5 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (2 : Fin ((43 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice2Cell6 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (2 : Fin ((43 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice2Cell7 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (2 : Fin ((43 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice2Cell8 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (2 : Fin ((43 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice2Cell9 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (2 : Fin ((43 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice2Cell10 : Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice
    (2 : Fin ((43 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 52) (Row052From000Column (indexAfter
    (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row052From000Witnesses[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row052From000[(indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row052From000Slice2 : ∀ j : Fin (indexSliceWidth 43 (2 : Fin ((43 + 15) / 16))),
    Row052From000Claim (indexAfter (n := 95) 52 (indexFromSlice (2 : Fin ((43 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row052From000Slice2Cell0
  · exact Row052From000Slice2Cell1
  · exact Row052From000Slice2Cell2
  · exact Row052From000Slice2Cell3
  · exact Row052From000Slice2Cell4
  · exact Row052From000Slice2Cell5
  · exact Row052From000Slice2Cell6
  · exact Row052From000Slice2Cell7
  · exact Row052From000Slice2Cell8
  · exact Row052From000Slice2Cell9
  · exact Row052From000Slice2Cell10

theorem Row052From000Tail : ∀ j : Fin 43, Row052From000Claim (indexAfter (n := 95) 52 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row052From000Slice0
  · exact Row052From000Slice1
  · exact Row052From000Slice2

theorem Row052From000Check : ∀ j : Fin 95, 52 ≤ j.val + 0 → Row052From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 52) Row052From000Tail j hupper


theorem Row052From000OK (j : Fin 95) (hupper : 52 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 52).val] = some F ∧
      decodeFlag root block.flags[(Row052From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row052From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row052From000Check j hupper)



/-- The pattern keys and flag relabelings for row 053 starting at column 000. -/
noncomputable def Row053From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07606 v12758;v07622 v12779;v07586 v\
      12772;v07615 v12788;v09610 v12807;v09564 v12803;v09531 v12771;v09590 v12771;v09597 v1281\
      3;v10318 v13532;v10287 v13471;v10339 v13544;v10325 v13537;v10332 v13489;v10346 v13551;v0\
      7590 v10349;v07619 v10334;v07620 v10407;v07619 v10301;v07620 v10394;v10371 v13561;v1038\
      5 v13614;v10409 v13594;v10338 v13595;v10396 v13514;v10305 v13515;v12807 v13574;v12774 v1\
      3539;v12778 v13593;v12823 v13579;v12774 v13492;v12778 v13586;v13532 v14642;v13478 v14620\
      \x3bv13598 v14646;v13543 v14647;v13584 v14624;v13591 v14628;v13496 v14631;v02535;v02542;\
      v02546"

/-- The serialization and relabeling witnesses for row 053 from column 000. -/
noncomputable def Row053From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07606/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove242 v12758/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove538;v07622/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove242 v12779/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove538;v07586/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove244 v\
    12772/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskM\
    ove538;v07615/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    01.maskMove245 v12788/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0004.maskMove541;v09610/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0001.maskMove248 v12807/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0004.maskMove546;v09564/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0001.maskMove247 v12803/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove546;v09531/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove247 v12771/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove544;v09590/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove247 v12771/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove545;v09597/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove24\
    8 v12813/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove546;v10318/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove252 v13532/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove548;v10287/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove251 v13471/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove548;v10339/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove251 v13544/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove548;v10325/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove251 v13537/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove549;v10332/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove251 v13489/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove549;v103\
    46/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    251 v13551/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove548;v07590/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove264 v10349/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove561;v07619/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove264 v10334/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove562;v07620/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove262 v10407/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove562;v07619/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove265 v10301/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove562;v07620/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove263 v10394/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove561;v1\
    0371/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve267 v13561/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove566;v10385/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove267 v13614/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove565;v10409/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove268 v13594/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove566;v10338/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove267 v13595/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove565;v10396/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove268 v13514/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove566;v10305/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove267 v13515/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove565;\
    v12807/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move293 v13574/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove579;v12774/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove293 v13539/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove579;v12778/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove291 v13593/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove578;v12823/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove293 v13579/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove578;v12774/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove294 v13492/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;v12778/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove292 v13586\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove57\
    8;v13532/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove296 v14642/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove583;v13478/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove296 v14620/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove582;v13598/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove296 v14646/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove588;v13543/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove297 v14647/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove584;v13584/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove296 v14624/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove586;v13591/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove296 v146\
    28/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    590;v13496/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove297 v14631/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove585;v02535/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0000.maskMove19;v02542/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0000.maskMove24;v02546/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0000.maskMove20"

/-- The block column at an offset from column 000 in row 053. -/
noncomputable def Row053From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 053 from column 000. -/
abbrev Row053From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 53) (Row053From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row053From000Witnesses[j.val]?.getD []) (Row053From000[j.val]?.getD ([], [])).1 = true

theorem Row053From000Slice0Cell0 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell1 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell2 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell3 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell4 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell5 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell6 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell7 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell8 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell9 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell10 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell11 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell12 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell13 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell14 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0Cell15 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (0 : Fin ((42 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice0 : ∀ j : Fin (indexSliceWidth 42 (0 : Fin ((42 + 15) / 16))),
    Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice (0 : Fin ((42 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row053From000Slice0Cell0
  · exact Row053From000Slice0Cell1
  · exact Row053From000Slice0Cell2
  · exact Row053From000Slice0Cell3
  · exact Row053From000Slice0Cell4
  · exact Row053From000Slice0Cell5
  · exact Row053From000Slice0Cell6
  · exact Row053From000Slice0Cell7
  · exact Row053From000Slice0Cell8
  · exact Row053From000Slice0Cell9
  · exact Row053From000Slice0Cell10
  · exact Row053From000Slice0Cell11
  · exact Row053From000Slice0Cell12
  · exact Row053From000Slice0Cell13
  · exact Row053From000Slice0Cell14
  · exact Row053From000Slice0Cell15

theorem Row053From000Slice1Cell0 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell1 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell2 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell3 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell4 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell5 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell6 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell7 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell8 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell9 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell10 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell11 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell12 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell13 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell14 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1Cell15 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (1 : Fin ((42 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice1 : ∀ j : Fin (indexSliceWidth 42 (1 : Fin ((42 + 15) / 16))),
    Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice (1 : Fin ((42 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row053From000Slice1Cell0
  · exact Row053From000Slice1Cell1
  · exact Row053From000Slice1Cell2
  · exact Row053From000Slice1Cell3
  · exact Row053From000Slice1Cell4
  · exact Row053From000Slice1Cell5
  · exact Row053From000Slice1Cell6
  · exact Row053From000Slice1Cell7
  · exact Row053From000Slice1Cell8
  · exact Row053From000Slice1Cell9
  · exact Row053From000Slice1Cell10
  · exact Row053From000Slice1Cell11
  · exact Row053From000Slice1Cell12
  · exact Row053From000Slice1Cell13
  · exact Row053From000Slice1Cell14
  · exact Row053From000Slice1Cell15

theorem Row053From000Slice2Cell0 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (2 : Fin ((42 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice2Cell1 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (2 : Fin ((42 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice2Cell2 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (2 : Fin ((42 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice2Cell3 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (2 : Fin ((42 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice2Cell4 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (2 : Fin ((42 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice2Cell5 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (2 : Fin ((42 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice2Cell6 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (2 : Fin ((42 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice2Cell7 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (2 : Fin ((42 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice2Cell8 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (2 : Fin ((42 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice2Cell9 : Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice
    (2 : Fin ((42 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 53) (Row053From000Column (indexAfter
    (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row053From000Witnesses[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row053From000[(indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row053From000Slice2 : ∀ j : Fin (indexSliceWidth 42 (2 : Fin ((42 + 15) / 16))),
    Row053From000Claim (indexAfter (n := 95) 53 (indexFromSlice (2 : Fin ((42 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row053From000Slice2Cell0
  · exact Row053From000Slice2Cell1
  · exact Row053From000Slice2Cell2
  · exact Row053From000Slice2Cell3
  · exact Row053From000Slice2Cell4
  · exact Row053From000Slice2Cell5
  · exact Row053From000Slice2Cell6
  · exact Row053From000Slice2Cell7
  · exact Row053From000Slice2Cell8
  · exact Row053From000Slice2Cell9

theorem Row053From000Tail : ∀ j : Fin 42, Row053From000Claim (indexAfter (n := 95) 53 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row053From000Slice0
  · exact Row053From000Slice1
  · exact Row053From000Slice2

theorem Row053From000Check : ∀ j : Fin 95, 53 ≤ j.val + 0 → Row053From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 53) Row053From000Tail j hupper


theorem Row053From000OK (j : Fin 95) (hupper : 53 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 53).val] = some F ∧
      decodeFlag root block.flags[(Row053From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row053From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row053From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows048From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 054 starting at column 000. -/
noncomputable def Row054From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07626 v12821;v07592 v12809;v07621 v1277\
    7;v09571 v12810;v09538 v12800;v09517 v12764;v09545 v12764;v09557 v12816;v10353 v13577;v10306 v\
    13497;v10405 v13571;v10372 v13531;v10386 v13477;v10398 v13590;v07573 v10315;v07597 v10308;v076\
    10 v10348;v07603 v10282;v07614 v10341;v10370 v13528;v10397 v13587;v10403 v13568;v10352 v13575;\
    v10384 v13474;v10304 v13494;v12760 v13527;v12747 v13520;v12781 v13560;v12790 v13553;v12754 v13\
    466;v12786 v13546;v13565 v14640;v13518 v14632;v13622 v14635;v13564 v14641;v13617 v14618;v1361\
    6 v14616;v13517 v14630;v02527;v02514;v02530"

/-- The serialization and relabeling witnesses for row 054 from column 000. -/
noncomputable def Row054From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07626/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove244 v12821/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove540;v07592/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove244 v12809/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove540;v07621/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove245 \
    v12777/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move541;v09571/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove247 v12810/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove544;v09538/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove247 v12800/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove544;v09517/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove247 v12764/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove544;v09545/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove247 v12764/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove545;v09557/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove247 v12816/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove544;v10353\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove25\
    2 v13577/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove549;v10306/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove251 v13497/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove548;v10405/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove251 v13571/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove549;v10372/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove251 v13531/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove549;v10386/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove251 v13477/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove549;v10398/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove252 v13590/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove549;v075\
    73/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    264 v10315/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove562;v07597/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0002.maskMove264 v10308/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove562;v07610/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove264 v10348/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove562;v07603/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove264 v10282/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove562;v07614/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove264 v10341/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove562;v10370/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove268 v13528/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove566;v1\
    0397/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve267 v13587/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove566;v10403/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove268 v13568/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove566;v10352/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove267 v13575/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove566;v10384/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove268 v13474/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove566;v10304/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove268 v13494/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove565;v12760/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove293 v13527/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;\
    v12747/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move293 v13520/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove579;v12781/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove293 v13560/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove579;v12790/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove293 v13553/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;v12754/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove293 v13466/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;v12786/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove293 v13546/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;v13565/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove296 v14640\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove59\
    0;v13518/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove296 v14632/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove582;v13622/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove297 v14635/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove590;v13564/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove297 v14641/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove586;v13617/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove296 v14618/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove586;v13616/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove297 v14616/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove590;v13517/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove297 v146\
    30/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    587;v02527/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove27;v02514/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0000.maskMove27;v02530/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0000.maskMove22"

/-- The block column at an offset from column 000 in row 054. -/
noncomputable def Row054From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 054 from column 000. -/
abbrev Row054From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 54) (Row054From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row054From000Witnesses[j.val]?.getD []) (Row054From000[j.val]?.getD ([], [])).1 = true

theorem Row054From000Slice0Cell0 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell1 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell2 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell3 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell4 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell5 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell6 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell7 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell8 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell9 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell10 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell11 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell12 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell13 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell14 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0Cell15 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (0 : Fin ((41 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice0 : ∀ j : Fin (indexSliceWidth 41 (0 : Fin ((41 + 15) / 16))),
    Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice (0 : Fin ((41 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row054From000Slice0Cell0
  · exact Row054From000Slice0Cell1
  · exact Row054From000Slice0Cell2
  · exact Row054From000Slice0Cell3
  · exact Row054From000Slice0Cell4
  · exact Row054From000Slice0Cell5
  · exact Row054From000Slice0Cell6
  · exact Row054From000Slice0Cell7
  · exact Row054From000Slice0Cell8
  · exact Row054From000Slice0Cell9
  · exact Row054From000Slice0Cell10
  · exact Row054From000Slice0Cell11
  · exact Row054From000Slice0Cell12
  · exact Row054From000Slice0Cell13
  · exact Row054From000Slice0Cell14
  · exact Row054From000Slice0Cell15

theorem Row054From000Slice1Cell0 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell1 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell2 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell3 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell4 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell5 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell6 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell7 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell8 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell9 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell10 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell11 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell12 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell13 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell14 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1Cell15 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (1 : Fin ((41 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice1 : ∀ j : Fin (indexSliceWidth 41 (1 : Fin ((41 + 15) / 16))),
    Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice (1 : Fin ((41 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row054From000Slice1Cell0
  · exact Row054From000Slice1Cell1
  · exact Row054From000Slice1Cell2
  · exact Row054From000Slice1Cell3
  · exact Row054From000Slice1Cell4
  · exact Row054From000Slice1Cell5
  · exact Row054From000Slice1Cell6
  · exact Row054From000Slice1Cell7
  · exact Row054From000Slice1Cell8
  · exact Row054From000Slice1Cell9
  · exact Row054From000Slice1Cell10
  · exact Row054From000Slice1Cell11
  · exact Row054From000Slice1Cell12
  · exact Row054From000Slice1Cell13
  · exact Row054From000Slice1Cell14
  · exact Row054From000Slice1Cell15

theorem Row054From000Slice2Cell0 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (2 : Fin ((41 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice2Cell1 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (2 : Fin ((41 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice2Cell2 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (2 : Fin ((41 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice2Cell3 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (2 : Fin ((41 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice2Cell4 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (2 : Fin ((41 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice2Cell5 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (2 : Fin ((41 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice2Cell6 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (2 : Fin ((41 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice2Cell7 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (2 : Fin ((41 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice2Cell8 : Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice
    (2 : Fin ((41 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 54) (Row054From000Column (indexAfter
    (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row054From000Witnesses[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row054From000[(indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row054From000Slice2 : ∀ j : Fin (indexSliceWidth 41 (2 : Fin ((41 + 15) / 16))),
    Row054From000Claim (indexAfter (n := 95) 54 (indexFromSlice (2 : Fin ((41 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row054From000Slice2Cell0
  · exact Row054From000Slice2Cell1
  · exact Row054From000Slice2Cell2
  · exact Row054From000Slice2Cell3
  · exact Row054From000Slice2Cell4
  · exact Row054From000Slice2Cell5
  · exact Row054From000Slice2Cell6
  · exact Row054From000Slice2Cell7
  · exact Row054From000Slice2Cell8

theorem Row054From000Tail : ∀ j : Fin 41, Row054From000Claim (indexAfter (n := 95) 54 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row054From000Slice0
  · exact Row054From000Slice1
  · exact Row054From000Slice2

theorem Row054From000Check : ∀ j : Fin 95, 54 ≤ j.val + 0 → Row054From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 54) Row054From000Tail j hupper


theorem Row054From000OK (j : Fin 95) (hupper : 54 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 54).val] = some F ∧
      decodeFlag root block.flags[(Row054From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row054From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row054From000Check j hupper)



/-- The pattern keys and flag relabelings for row 055 starting at column 000. -/
noncomputable def Row055From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07568 v12799;v07575 v12763;v0953\
      1 v12778;v09517 v12764;v09511 v12751;v09524 v12757;v09524 v12794;v10325 v13543;v10292 v1\
      3490;v10372 v13531;v10358 v13524;v10365 v13470;v10365 v13557;v07584 v10335;v07610 v10348\
      \x3bv07598 v10401;v07614 v10302;v07604 v10382;v10324 v13540;v10331 v13581;v10352 v13575;\
      v10312 v13569;v10345 v13493;v10286 v13475;v12771 v13593;v12781 v13560;v12751 v13619;v127\
      94 v13612;v12786 v13513;v12757 v13612;v13537 v14647;v13490 v14625;v13564 v14641;v13524 v\
      14637;v13557 v14619;v13550 v14629;v13470 v14619;v02546;v02530;v02521"

/-- The serialization and relabeling witnesses for row 055 from column 000. -/
noncomputable def Row055From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07568/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove244 v12799/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove540;v07575/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove245 v12763/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove541;v09531/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove24\
    8 v12778/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove544;v09517/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove247 v12764/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove544;v09511/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove248 v12751/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove544;v09524/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove247 v12757/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove544;v09524/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove248 v12794/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove544;v10325/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove252 v13543/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove549;v102\
    92/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    252 v13490/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove548;v10372/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove251 v13531/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove549;v10358/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove252 v13524/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove549;v10365/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove251 v13470/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove549;v10365/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove252 v13557/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove549;v07584/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove264 v10335/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove561;v0\
    7610/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve264 v10348/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove562;v07598/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove262 v10401/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove561;v07614/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove265 v10302/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove561;v07604/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove262 v10382/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove561;v10324/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove267 v13540/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove566;v10331/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove267 v13581/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove565;\
    v10352/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move267 v13575/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove566;v10312/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove267 v13569/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove565;v10345/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove267 v13493/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove566;v10286/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove267 v13475/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove565;v12771/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove291 v13593/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;v12781/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove293 v13560\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove57\
    9;v12751/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove291 v13619/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove579;v12794/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove291 v13612/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove578;v12786/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove294 v13513/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;v12757/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove291 v13612/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;v13537/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove297 v14647/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove585;v13490/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove296 v146\
    25/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    583;v13564/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove297 v14641/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove586;v13524/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove297 v14637/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove585;v13557/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove297 v14619/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove584;v13550/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove297 v14629/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove589;v13470/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove297 v14619/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove585;v02546/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove21;v02\
    530/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMov\
    e22;v02521/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove21"

/-- The block column at an offset from column 000 in row 055. -/
noncomputable def Row055From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 055 from column 000. -/
abbrev Row055From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 55) (Row055From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row055From000Witnesses[j.val]?.getD []) (Row055From000[j.val]?.getD ([], [])).1 = true

theorem Row055From000Slice0Cell0 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell1 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell2 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell3 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell4 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell5 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell6 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell7 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell8 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell9 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell10 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell11 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell12 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell13 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell14 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0Cell15 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (0 : Fin ((40 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice0 : ∀ j : Fin (indexSliceWidth 40 (0 : Fin ((40 + 15) / 16))),
    Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice (0 : Fin ((40 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row055From000Slice0Cell0
  · exact Row055From000Slice0Cell1
  · exact Row055From000Slice0Cell2
  · exact Row055From000Slice0Cell3
  · exact Row055From000Slice0Cell4
  · exact Row055From000Slice0Cell5
  · exact Row055From000Slice0Cell6
  · exact Row055From000Slice0Cell7
  · exact Row055From000Slice0Cell8
  · exact Row055From000Slice0Cell9
  · exact Row055From000Slice0Cell10
  · exact Row055From000Slice0Cell11
  · exact Row055From000Slice0Cell12
  · exact Row055From000Slice0Cell13
  · exact Row055From000Slice0Cell14
  · exact Row055From000Slice0Cell15

theorem Row055From000Slice1Cell0 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell1 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell2 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell3 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell4 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell5 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell6 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell7 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell8 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell9 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell10 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell11 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell12 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell13 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell14 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1Cell15 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (1 : Fin ((40 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice1 : ∀ j : Fin (indexSliceWidth 40 (1 : Fin ((40 + 15) / 16))),
    Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice (1 : Fin ((40 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row055From000Slice1Cell0
  · exact Row055From000Slice1Cell1
  · exact Row055From000Slice1Cell2
  · exact Row055From000Slice1Cell3
  · exact Row055From000Slice1Cell4
  · exact Row055From000Slice1Cell5
  · exact Row055From000Slice1Cell6
  · exact Row055From000Slice1Cell7
  · exact Row055From000Slice1Cell8
  · exact Row055From000Slice1Cell9
  · exact Row055From000Slice1Cell10
  · exact Row055From000Slice1Cell11
  · exact Row055From000Slice1Cell12
  · exact Row055From000Slice1Cell13
  · exact Row055From000Slice1Cell14
  · exact Row055From000Slice1Cell15

theorem Row055From000Slice2Cell0 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (2 : Fin ((40 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice2Cell1 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (2 : Fin ((40 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice2Cell2 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (2 : Fin ((40 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice2Cell3 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (2 : Fin ((40 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice2Cell4 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (2 : Fin ((40 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice2Cell5 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (2 : Fin ((40 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice2Cell6 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (2 : Fin ((40 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice2Cell7 : Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice
    (2 : Fin ((40 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 55) (Row055From000Column (indexAfter
    (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row055From000Witnesses[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row055From000[(indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row055From000Slice2 : ∀ j : Fin (indexSliceWidth 40 (2 : Fin ((40 + 15) / 16))),
    Row055From000Claim (indexAfter (n := 95) 55 (indexFromSlice (2 : Fin ((40 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row055From000Slice2Cell0
  · exact Row055From000Slice2Cell1
  · exact Row055From000Slice2Cell2
  · exact Row055From000Slice2Cell3
  · exact Row055From000Slice2Cell4
  · exact Row055From000Slice2Cell5
  · exact Row055From000Slice2Cell6
  · exact Row055From000Slice2Cell7

theorem Row055From000Tail : ∀ j : Fin 40, Row055From000Claim (indexAfter (n := 95) 55 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row055From000Slice0
  · exact Row055From000Slice1
  · exact Row055From000Slice2

theorem Row055From000Check : ∀ j : Fin 95, 55 ≤ j.val + 0 → Row055From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 55) Row055From000Tail j hupper


theorem Row055From000OK (j : Fin 95) (hupper : 55 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 55).val] = some F ∧
      decodeFlag root block.flags[(Row055From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row055From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row055From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows048From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows056From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 056 starting at column 000. -/
noncomputable def Row056From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07605 v12756;v09564 v12774;v09551 v12\
    767;v09517 v12781;v09557 v12786;v09545 v12790;v10339 v13598;v10306 v13518;v10410 v13597;v1037\
    2 v13564;v10398 v13517;v10386 v13617;v07579 v10321;v07585 v10320;v07574 v10368;v07585 v10289;v\
    07574 v10361;v10323 v13535;v10344 v13548;v10337 v13541;v10317 v13529;v10330 v13486;v10285 v134\
    68;v12803 v13539;v12767 v13534;v12764 v13560;v12816 v13546;v12767 v13485;v12764 v13553;v13544 \
    v14646;v13497 v14632;v13597 v14645;v13531 v14641;v13590 v14630;v13583 v14623;v13477 v14618;v02\
    542;v02540;v02530"

/-- The serialization and relabeling witnesses for row 056 from column 000. -/
noncomputable def Row056From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07605/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove244 v12756/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove540;v09564/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove248 v12774/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove546;v09551\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove24\
    8 v12767/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove546;v09517/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove248 v12781/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove546;v09557/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove248 v12786/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove546;v09545/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove248 v12790/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove546;v10339/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove252 v13598/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove548;v10306/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove252 v13518/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove548;v104\
    10/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    252 v13597/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove549;v10372/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove252 v13564/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove549;v10398/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove251 v13517/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove549;v10386/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove252 v13617/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove548;v07579/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove264 v10321/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove561;v07585/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove262 v10320/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove562;v0\
    7574/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve262 v10368/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove561;v07585/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove263 v10289/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove562;v07574/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove263 v10361/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove561;v10323/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove268 v13535/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove566;v10344/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove268 v13548/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove565;v10337/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove268 v13541/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove565;\
    v10317/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move268 v13529/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove565;v10330/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove268 v13486/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove566;v10285/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove268 v13468/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove565;v12803/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove293 v13539/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove578;v12767/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove293 v13534/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove579;v12764/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove291 v13560\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove57\
    8;v12816/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove291 v13546/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove578;v12767/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove294 v13485/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove579;v12764/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove292 v13553/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove578;v13544/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove296 v14646/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove589;v13497/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove296 v14632/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove583;v13597/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove297 v146\
    45/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    590;v13531/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove297 v14641/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove587;v13590/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove297 v14630/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove586;v13583/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove297 v14623/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove590;v13477/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove297 v14618/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove587;v02542/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove25;v02540/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove27;v02530/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove23"

/-- The block column at an offset from column 000 in row 056. -/
noncomputable def Row056From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 056 from column 000. -/
abbrev Row056From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 56) (Row056From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row056From000Witnesses[j.val]?.getD []) (Row056From000[j.val]?.getD ([], [])).1 = true

theorem Row056From000Slice0Cell0 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template199
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell1 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell2 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell3 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell4 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell5 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template200
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell6 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell7 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell8 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell9 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell10 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell11 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template201
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell12 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell13 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell14 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0Cell15 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (0 : Fin ((39 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice0 : ∀ j : Fin (indexSliceWidth 39 (0 : Fin ((39 + 15) / 16))),
    Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice (0 : Fin ((39 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row056From000Slice0Cell0
  · exact Row056From000Slice0Cell1
  · exact Row056From000Slice0Cell2
  · exact Row056From000Slice0Cell3
  · exact Row056From000Slice0Cell4
  · exact Row056From000Slice0Cell5
  · exact Row056From000Slice0Cell6
  · exact Row056From000Slice0Cell7
  · exact Row056From000Slice0Cell8
  · exact Row056From000Slice0Cell9
  · exact Row056From000Slice0Cell10
  · exact Row056From000Slice0Cell11
  · exact Row056From000Slice0Cell12
  · exact Row056From000Slice0Cell13
  · exact Row056From000Slice0Cell14
  · exact Row056From000Slice0Cell15

theorem Row056From000Slice1Cell0 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template202
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell1 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell2 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell3 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell4 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell5 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell6 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template203
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell7 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell8 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell9 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell10 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell11 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell12 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template204
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell13 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell14 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1Cell15 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (1 : Fin ((39 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice1 : ∀ j : Fin (indexSliceWidth 39 (1 : Fin ((39 + 15) / 16))),
    Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice (1 : Fin ((39 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row056From000Slice1Cell0
  · exact Row056From000Slice1Cell1
  · exact Row056From000Slice1Cell2
  · exact Row056From000Slice1Cell3
  · exact Row056From000Slice1Cell4
  · exact Row056From000Slice1Cell5
  · exact Row056From000Slice1Cell6
  · exact Row056From000Slice1Cell7
  · exact Row056From000Slice1Cell8
  · exact Row056From000Slice1Cell9
  · exact Row056From000Slice1Cell10
  · exact Row056From000Slice1Cell11
  · exact Row056From000Slice1Cell12
  · exact Row056From000Slice1Cell13
  · exact Row056From000Slice1Cell14
  · exact Row056From000Slice1Cell15

theorem Row056From000Slice2Cell0 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (2 : Fin ((39 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice2Cell1 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (2 : Fin ((39 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice2Cell2 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (2 : Fin ((39 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice2Cell3 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (2 : Fin ((39 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template205
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice2Cell4 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (2 : Fin ((39 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice2Cell5 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (2 : Fin ((39 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice2Cell6 : Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice
    (2 : Fin ((39 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 56) (Row056From000Column (indexAfter
    (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template206
      (Row056From000Witnesses[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row056From000[(indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row056From000Slice2 : ∀ j : Fin (indexSliceWidth 39 (2 : Fin ((39 + 15) / 16))),
    Row056From000Claim (indexAfter (n := 95) 56 (indexFromSlice (2 : Fin ((39 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row056From000Slice2Cell0
  · exact Row056From000Slice2Cell1
  · exact Row056From000Slice2Cell2
  · exact Row056From000Slice2Cell3
  · exact Row056From000Slice2Cell4
  · exact Row056From000Slice2Cell5
  · exact Row056From000Slice2Cell6

theorem Row056From000Tail : ∀ j : Fin 39, Row056From000Claim (indexAfter (n := 95) 56 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row056From000Slice0
  · exact Row056From000Slice1
  · exact Row056From000Slice2

theorem Row056From000Check : ∀ j : Fin 95, 56 ≤ j.val + 0 → Row056From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 56) Row056From000Tail j hupper


theorem Row056From000OK (j : Fin 95) (hupper : 56 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 56).val] = some F ∧
      decodeFlag root block.flags[(Row056From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row056From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row056From000Check j hupper)



/-- The pattern keys and flag relabelings for row 057 starting at column 000. -/
noncomputable def Row057From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07211 v11966;v07151 v11949;v07125 v1\
    1971;v07185 v11971;v07205 v11977;v10048 v13128;v10041 v13116;v09943 v13119;v09852 v13087;v0990\
    1 v13048;v10006 v13083;v06299 v09126;v06222 v09100;v06306 v09136;v06264 v09100;v06320 v09136;v\
    12567 v12986;v12574 v12942;v12550 v12967;v12540 v12992;v12529 v12856;v12560 v12902;v08762 v120\
    63;v08671 v12031;v08769 v12073;v08776 v12068;v08720 v12031;v08790 v12073;v12736 v13345;v12718 \
    v13301;v12705 v13326;v12641 v13351;v12665 v13215;v12622 v13171;v12690 v13261;v01902;v01849;v01\
    918"

/-- The serialization and relabeling witnesses for row 057 from column 000. -/
noncomputable def Row057From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07211/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove253 v11966/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove550;v071\
      51/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove253 v11949/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0004.maskMove550;v07125/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove253 v11971/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove550;v07185/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove254 v11971/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove553;v07205/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
      ve254 v11977/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0004.maskMove551;v10048/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0001.maskMove255 v13128/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove557;v10041/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13116/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove557;v09943/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove25\
      5 v13119/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      004.maskMove555;v09852/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove255 v13087/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0004.maskMove555;v09901/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13048/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove557;v10006/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v1\
      3083/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
      maskMove557;v06299/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0002.maskMove269 v09126/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0004.maskMove567;v06222/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v09100/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove567;v06306/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v09136\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
      Move567;v06264/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0002.maskMove269 v09100/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0004.maskMove569;v06320/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v09136/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove569;v12567/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove275 v12986/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
      573;v12574/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0002.maskMove275 v12942/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0004.maskMove573;v12550/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0002.maskMove275 v12967/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;v12540/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove273 v12992/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;\
      v12529/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      2.maskMove275 v12856/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0004.maskMove573;v12560/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0002.maskMove274 v12902/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;v08762/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12063/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove591;v086\
      71/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
      skMove298 v12031/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0004.maskMove591;v08769/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0002.maskMove298 v12073/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove591;v08776/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12068/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove591;v08720/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
      ve298 v12031/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0004.maskMove593;v08790/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0002.maskMove298 v12073/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove593;v12736/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove302 v13345/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12718/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove30\
      2 v13301/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      004.maskMove597;v12705/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0002.maskMove301 v13326/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0004.maskMove597;v12641/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove301 v13351/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12665/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove302 v1\
      3215/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
      maskMove597;v12622/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0002.maskMove302 v13171/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0004.maskMove597;v12690/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove302 v13261/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v01902/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01849/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
      ove28;v01918/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0000.maskMove28"

/-- The block column at an offset from column 000 in row 057. -/
noncomputable def Row057From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 057 from column 000. -/
abbrev Row057From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 57) (Row057From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row057From000Witnesses[j.val]?.getD []) (Row057From000[j.val]?.getD ([], [])).1 = true

theorem Row057From000Slice0Cell0 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell1 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell2 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell3 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell4 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell5 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell6 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell7 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell8 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell9 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell10 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell11 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell12 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell13 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell14 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0Cell15 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (0 : Fin ((38 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice0 : ∀ j : Fin (indexSliceWidth 38 (0 : Fin ((38 + 15) / 16))),
    Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice (0 : Fin ((38 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row057From000Slice0Cell0
  · exact Row057From000Slice0Cell1
  · exact Row057From000Slice0Cell2
  · exact Row057From000Slice0Cell3
  · exact Row057From000Slice0Cell4
  · exact Row057From000Slice0Cell5
  · exact Row057From000Slice0Cell6
  · exact Row057From000Slice0Cell7
  · exact Row057From000Slice0Cell8
  · exact Row057From000Slice0Cell9
  · exact Row057From000Slice0Cell10
  · exact Row057From000Slice0Cell11
  · exact Row057From000Slice0Cell12
  · exact Row057From000Slice0Cell13
  · exact Row057From000Slice0Cell14
  · exact Row057From000Slice0Cell15

theorem Row057From000Slice1Cell0 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell1 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell2 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell3 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell4 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell5 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell6 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell7 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell8 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell9 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell10 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell11 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell12 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell13 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell14 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1Cell15 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (1 : Fin ((38 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice1 : ∀ j : Fin (indexSliceWidth 38 (1 : Fin ((38 + 15) / 16))),
    Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice (1 : Fin ((38 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row057From000Slice1Cell0
  · exact Row057From000Slice1Cell1
  · exact Row057From000Slice1Cell2
  · exact Row057From000Slice1Cell3
  · exact Row057From000Slice1Cell4
  · exact Row057From000Slice1Cell5
  · exact Row057From000Slice1Cell6
  · exact Row057From000Slice1Cell7
  · exact Row057From000Slice1Cell8
  · exact Row057From000Slice1Cell9
  · exact Row057From000Slice1Cell10
  · exact Row057From000Slice1Cell11
  · exact Row057From000Slice1Cell12
  · exact Row057From000Slice1Cell13
  · exact Row057From000Slice1Cell14
  · exact Row057From000Slice1Cell15

theorem Row057From000Slice2Cell0 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (2 : Fin ((38 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice2Cell1 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (2 : Fin ((38 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice2Cell2 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (2 : Fin ((38 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice2Cell3 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (2 : Fin ((38 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice2Cell4 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (2 : Fin ((38 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice2Cell5 : Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice
    (2 : Fin ((38 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 57) (Row057From000Column (indexAfter
    (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row057From000Witnesses[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row057From000[(indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row057From000Slice2 : ∀ j : Fin (indexSliceWidth 38 (2 : Fin ((38 + 15) / 16))),
    Row057From000Claim (indexAfter (n := 95) 57 (indexFromSlice (2 : Fin ((38 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row057From000Slice2Cell0
  · exact Row057From000Slice2Cell1
  · exact Row057From000Slice2Cell2
  · exact Row057From000Slice2Cell3
  · exact Row057From000Slice2Cell4
  · exact Row057From000Slice2Cell5

theorem Row057From000Tail : ∀ j : Fin 38, Row057From000Claim (indexAfter (n := 95) 57 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row057From000Slice0
  · exact Row057From000Slice1
  · exact Row057From000Slice2

theorem Row057From000Check : ∀ j : Fin 95, 57 ≤ j.val + 0 → Row057From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 57) Row057From000Tail j hupper


theorem Row057From000OK (j : Fin 95) (hupper : 57 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 57).val] = some F ∧
      decodeFlag root block.flags[(Row057From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row057From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row057From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows056From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 058 starting at column 000. -/
noncomputable def Row058From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07131 v11944;v07105 v11954;v07138 v\
    11954;v07145 v11960;v09943 v13119;v09936 v13112;v09908 v13109;v09817 v13073;v09866 v13045;v099\
    22 v13076;v06222 v09100;v06208 v09089;v06229 v09112;v06215 v09095;v06243 v09119;v12550 v12967;\
    v12560 v12936;v12546 v12961;v12523 v12973;v12522 v12850;v12557 v12895;v08671 v12031;v08657 v12\
    020;v08678 v12043;v08685 v12037;v08664 v12026;v08699 v12050;v12705 v13326;v12698 v13295;v1267\
    3 v13320;v12602 v13332;v12652 v13209;v12615 v13165;v12686 v13254;v01849;v01833;v01865"

/-- The serialization and relabeling witnesses for row 058 from column 000. -/
noncomputable def Row058From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07131/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove253 v11944/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove550;v07105/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove253 v11954/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove550;v071\
    38/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    254 v11954/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove553;v07145/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove254 v11960/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove551;v09943/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove255 v13119/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove555;v09936/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13112/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove557;v09908/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13109/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove555;v09817/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13073/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove555;v0\
    9866/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve255 v13045/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove555;v09922/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove255 v13076/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove557;v06222/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove269 v09100/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove567;v06208/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v09089/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove567;v06229/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v09112/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove567;v06215/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v09095/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove567;\
    v06243/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move269 v09119/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove567;v12550/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove275 v12967/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove573;v12560/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove275 v12936/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;v12546/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove275 v12961/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;v12523/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove272 v12973/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;v12522/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove275 v12850\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove57\
    3;v12557/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove275 v12895/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove573;v08671/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove298 v12031/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove591;v08657/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove298 v12020/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove591;v08678/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12043/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove591;v08685/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12037/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove591;v08664/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v120\
    26/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    591;v08699/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove298 v12050/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove591;v12705/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove301 v13326/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove597;v12698/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove301 v13295/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12673/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove301 v13320/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12602/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove301 v13332/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12652/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove301 v1\
    3209/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve597;v12615/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove302 v13165/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove597;v12686/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove302 v13254/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove597;v01849/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01833/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01865/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28"

/-- The block column at an offset from column 000 in row 058. -/
noncomputable def Row058From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 058 from column 000. -/
abbrev Row058From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 58) (Row058From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row058From000Witnesses[j.val]?.getD []) (Row058From000[j.val]?.getD ([], [])).1 = true

theorem Row058From000Slice0Cell0 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell1 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell2 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell3 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell4 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell5 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell6 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell7 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell8 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell9 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell10 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell11 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell12 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell13 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell14 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0Cell15 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (0 : Fin ((37 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice0 : ∀ j : Fin (indexSliceWidth 37 (0 : Fin ((37 + 15) / 16))),
    Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice (0 : Fin ((37 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row058From000Slice0Cell0
  · exact Row058From000Slice0Cell1
  · exact Row058From000Slice0Cell2
  · exact Row058From000Slice0Cell3
  · exact Row058From000Slice0Cell4
  · exact Row058From000Slice0Cell5
  · exact Row058From000Slice0Cell6
  · exact Row058From000Slice0Cell7
  · exact Row058From000Slice0Cell8
  · exact Row058From000Slice0Cell9
  · exact Row058From000Slice0Cell10
  · exact Row058From000Slice0Cell11
  · exact Row058From000Slice0Cell12
  · exact Row058From000Slice0Cell13
  · exact Row058From000Slice0Cell14
  · exact Row058From000Slice0Cell15

theorem Row058From000Slice1Cell0 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell1 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell2 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell3 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell4 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell5 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell6 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell7 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell8 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell9 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell10 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell11 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell12 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell13 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell14 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1Cell15 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (1 : Fin ((37 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice1 : ∀ j : Fin (indexSliceWidth 37 (1 : Fin ((37 + 15) / 16))),
    Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice (1 : Fin ((37 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row058From000Slice1Cell0
  · exact Row058From000Slice1Cell1
  · exact Row058From000Slice1Cell2
  · exact Row058From000Slice1Cell3
  · exact Row058From000Slice1Cell4
  · exact Row058From000Slice1Cell5
  · exact Row058From000Slice1Cell6
  · exact Row058From000Slice1Cell7
  · exact Row058From000Slice1Cell8
  · exact Row058From000Slice1Cell9
  · exact Row058From000Slice1Cell10
  · exact Row058From000Slice1Cell11
  · exact Row058From000Slice1Cell12
  · exact Row058From000Slice1Cell13
  · exact Row058From000Slice1Cell14
  · exact Row058From000Slice1Cell15

theorem Row058From000Slice2Cell0 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (2 : Fin ((37 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice2Cell1 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (2 : Fin ((37 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice2Cell2 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (2 : Fin ((37 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice2Cell3 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (2 : Fin ((37 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice2Cell4 : Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice
    (2 : Fin ((37 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 58) (Row058From000Column (indexAfter
    (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row058From000Witnesses[(indexAfter (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row058From000[(indexAfter (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row058From000Slice2 : ∀ j : Fin (indexSliceWidth 37 (2 : Fin ((37 + 15) / 16))),
    Row058From000Claim (indexAfter (n := 95) 58 (indexFromSlice (2 : Fin ((37 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row058From000Slice2Cell0
  · exact Row058From000Slice2Cell1
  · exact Row058From000Slice2Cell2
  · exact Row058From000Slice2Cell3
  · exact Row058From000Slice2Cell4

theorem Row058From000Tail : ∀ j : Fin 37, Row058From000Claim (indexAfter (n := 95) 58 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row058From000Slice0
  · exact Row058From000Slice1
  · exact Row058From000Slice2

theorem Row058From000Check : ∀ j : Fin 95, 58 ≤ j.val + 0 → Row058From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 58) Row058From000Tail j hupper


theorem Row058From000OK (j : Fin 95) (hupper : 58 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 58).val] = some F ∧
      decodeFlag root block.flags[(Row058From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row058From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row058From000Check j hupper)



/-- The pattern keys and flag relabelings for row 059 starting at column 000. -/
noncomputable def Row059From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07099 v11983;v07112 v11989;v0\
      7119 v11995;v09852 v13087;v09845 v13080;v09817 v13073;v09803 v13060;v09810 v13039;v0983\
      1 v13090;v06306 v09136;v06229 v09112;v06334 v09155;v06271 v09119;v06348 v09162;v12540 v1\
      2992;v12540 v12948;v12523 v12973;v12518 v13005;v12536 v12862;v12523 v12909;v08769 v12073\
      \x3bv08678 v12043;v08804 v12102;v08811 v12090;v08727 v12050;v08825 v12115;v12641 v13351;\
      v12634 v13307;v12602 v13332;v12588 v13364;v12595 v13221;v12629 v13177;v12616 v13268;v019\
      18;v01865;v01955"

/-- The serialization and relabeling witnesses for row 059 from column 000. -/
noncomputable def Row059From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07099/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove253 v11983/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove550;v0\
      7112/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
      maskMove254 v11989/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0004.maskMove551;v07119/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0001.maskMove254 v11995/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove551;v09852/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13087/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove555;v09845\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
      Move255 v13080/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0004.maskMove555;v09817/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0001.maskMove255 v13073/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove555;v09803/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13060/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove555;v09810/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
      255 v13039/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0004.maskMove555;v09831/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0001.maskMove255 v13090/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0004.maskMove557;v06306/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v09136/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove567;v06229/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 \
      v09112/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      4.maskMove567;v06334/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0002.maskMove269 v09155/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0004.maskMove567;v06271/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v09119/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove569;v06348/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v091\
      62/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
      skMove567;v12540/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0002.maskMove273 v12992/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0004.maskMove573;v12540/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove272 v12948/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;v12523/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove272 v12973/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
      ve573;v12518/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0002.maskMove273 v13005/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0004.maskMove573;v12536/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove275 v12862/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;v12523/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove273 v12909/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove57\
      3;v08769/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      002.maskMove298 v12073/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0004.maskMove591;v08678/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0002.maskMove298 v12043/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove591;v08804/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12102/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove591;v0\
      8811/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
      maskMove298 v12090/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0004.maskMove591;v08727/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0002.maskMove298 v12050/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove593;v08825/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12115/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove591;v12641\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
      Move301 v13351/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0004.maskMove597;v12634/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0002.maskMove301 v13307/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12602/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove301 v13332/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12588/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
      301 v13364/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0004.maskMove597;v12595/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0002.maskMove301 v13221/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12629/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove302 v13177/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12616/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove301 \
      v13268/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      4.maskMove597;v01918/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0000.maskMove28;v01865/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
      be0806c6e.MaskMoves.Part0000.maskMove28;v01955/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28"

/-- The block column at an offset from column 000 in row 059. -/
noncomputable def Row059From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 059 from column 000. -/
abbrev Row059From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 59) (Row059From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row059From000Witnesses[j.val]?.getD []) (Row059From000[j.val]?.getD ([], [])).1 = true

theorem Row059From000Slice0Cell0 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell1 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell2 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell3 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell4 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell5 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell6 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell7 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell8 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell9 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell10 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell11 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell12 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell13 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell14 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0Cell15 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (0 : Fin ((36 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice0 : ∀ j : Fin (indexSliceWidth 36 (0 : Fin ((36 + 15) / 16))),
    Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice (0 : Fin ((36 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row059From000Slice0Cell0
  · exact Row059From000Slice0Cell1
  · exact Row059From000Slice0Cell2
  · exact Row059From000Slice0Cell3
  · exact Row059From000Slice0Cell4
  · exact Row059From000Slice0Cell5
  · exact Row059From000Slice0Cell6
  · exact Row059From000Slice0Cell7
  · exact Row059From000Slice0Cell8
  · exact Row059From000Slice0Cell9
  · exact Row059From000Slice0Cell10
  · exact Row059From000Slice0Cell11
  · exact Row059From000Slice0Cell12
  · exact Row059From000Slice0Cell13
  · exact Row059From000Slice0Cell14
  · exact Row059From000Slice0Cell15

theorem Row059From000Slice1Cell0 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell1 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell2 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell3 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell4 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell5 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell6 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell7 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell8 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell9 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell10 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell11 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell12 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell13 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell14 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1Cell15 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (1 : Fin ((36 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice1 : ∀ j : Fin (indexSliceWidth 36 (1 : Fin ((36 + 15) / 16))),
    Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice (1 : Fin ((36 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row059From000Slice1Cell0
  · exact Row059From000Slice1Cell1
  · exact Row059From000Slice1Cell2
  · exact Row059From000Slice1Cell3
  · exact Row059From000Slice1Cell4
  · exact Row059From000Slice1Cell5
  · exact Row059From000Slice1Cell6
  · exact Row059From000Slice1Cell7
  · exact Row059From000Slice1Cell8
  · exact Row059From000Slice1Cell9
  · exact Row059From000Slice1Cell10
  · exact Row059From000Slice1Cell11
  · exact Row059From000Slice1Cell12
  · exact Row059From000Slice1Cell13
  · exact Row059From000Slice1Cell14
  · exact Row059From000Slice1Cell15

theorem Row059From000Slice2Cell0 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (2 : Fin ((36 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice2Cell1 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (2 : Fin ((36 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice2Cell2 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (2 : Fin ((36 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice2Cell3 : Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice
    (2 : Fin ((36 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 59) (Row059From000Column (indexAfter
    (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row059From000Witnesses[(indexAfter (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row059From000[(indexAfter (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row059From000Slice2 : ∀ j : Fin (indexSliceWidth 36 (2 : Fin ((36 + 15) / 16))),
    Row059From000Claim (indexAfter (n := 95) 59 (indexFromSlice (2 : Fin ((36 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row059From000Slice2Cell0
  · exact Row059From000Slice2Cell1
  · exact Row059From000Slice2Cell2
  · exact Row059From000Slice2Cell3

theorem Row059From000Tail : ∀ j : Fin 36, Row059From000Claim (indexAfter (n := 95) 59 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row059From000Slice0
  · exact Row059From000Slice1
  · exact Row059From000Slice2

theorem Row059From000Check : ∀ j : Fin 95, 59 ≤ j.val + 0 → Row059From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 59) Row059From000Tail j hupper


theorem Row059From000OK (j : Fin 95) (hupper : 59 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 59).val] = some F ∧
      decodeFlag root block.flags[(Row059From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row059From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row059From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows056From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows056From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 060 starting at column 000. -/
noncomputable def Row060From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07164 v11989;v07178 v12002;v0997\
    8 v13087;v09971 v13080;v09915 v13073;v09824 v13066;v09873 v13039;v09957 v13095;v06327 v09136;v\
    06250 v09112;v06355 v09168;v06292 v09119;v06390 v09174;v12583 v12992;v12579 v12948;v12551 v129\
    73;v12530 v13012;v12539 v12862;v12561 v12916;v08783 v12073;v08692 v12043;v08818 v12109;v08846 \
    v12090;v08741 v12050;v08874 v12121;v12730 v13351;v12725 v13307;v12680 v13332;v12609 v13371;v12\
    659 v13221;v12633 v13177;v12697 v13275;v01918;v01865;v01976"

/-- The serialization and relabeling witnesses for row 060 from column 000. -/
noncomputable def Row060From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07164/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove253 v11989/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove554;v07178/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove253 v12002/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove552;v0\
    9978/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve255 v13087/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove556;v09971/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove255 v13080/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove556;v09915/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove255 v13073/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove556;v09824/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13066/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove555;v09873/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13039/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove556;v09957/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13095/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove557;\
    v06327/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move269 v09136/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove568;v06250/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove269 v09112/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove568;v06355/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove269 v09168/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove567;v06292/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v09119/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove570;v06390/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v09174/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove569;v12583/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove275 v12992\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove57\
    4;v12579/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove274 v12948/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove574;v12551/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove272 v12973/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove574;v12530/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove272 v13012/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;v12539/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove274 v12862/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove574;v12561/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove273 v12916/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;v08783/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v120\
    73/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    592;v08692/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove298 v12043/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove592;v08818/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove298 v12109/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove591;v08846/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove298 v12090/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove592;v08741/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12050/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove594;v08874/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12121/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove592;v12730/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove301 v1\
    3351/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve598;v12725/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove302 v13307/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove598;v12680/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove301 v13332/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove598;v12609/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove301 v13371/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12659/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove301 v13221/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove598;v12633/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove302 v13177/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove598;v12697/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove302 \
    v13275/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move597;v01918/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    000.maskMove29;v01865/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0000.maskMove29;v01976/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0000.maskMove28"

/-- The block column at an offset from column 000 in row 060. -/
noncomputable def Row060From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 060 from column 000. -/
abbrev Row060From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 60) (Row060From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row060From000Witnesses[j.val]?.getD []) (Row060From000[j.val]?.getD ([], [])).1 = true

theorem Row060From000Slice0Cell0 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell1 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell2 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell3 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell4 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell5 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell6 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell7 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell8 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell9 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell10 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell11 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell12 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell13 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell14 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0Cell15 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (0 : Fin ((35 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice0 : ∀ j : Fin (indexSliceWidth 35 (0 : Fin ((35 + 15) / 16))),
    Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice (0 : Fin ((35 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row060From000Slice0Cell0
  · exact Row060From000Slice0Cell1
  · exact Row060From000Slice0Cell2
  · exact Row060From000Slice0Cell3
  · exact Row060From000Slice0Cell4
  · exact Row060From000Slice0Cell5
  · exact Row060From000Slice0Cell6
  · exact Row060From000Slice0Cell7
  · exact Row060From000Slice0Cell8
  · exact Row060From000Slice0Cell9
  · exact Row060From000Slice0Cell10
  · exact Row060From000Slice0Cell11
  · exact Row060From000Slice0Cell12
  · exact Row060From000Slice0Cell13
  · exact Row060From000Slice0Cell14
  · exact Row060From000Slice0Cell15

theorem Row060From000Slice1Cell0 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell1 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell2 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell3 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell4 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell5 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell6 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell7 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell8 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell9 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell10 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell11 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell12 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell13 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell14 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1Cell15 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (1 : Fin ((35 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice1 : ∀ j : Fin (indexSliceWidth 35 (1 : Fin ((35 + 15) / 16))),
    Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice (1 : Fin ((35 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row060From000Slice1Cell0
  · exact Row060From000Slice1Cell1
  · exact Row060From000Slice1Cell2
  · exact Row060From000Slice1Cell3
  · exact Row060From000Slice1Cell4
  · exact Row060From000Slice1Cell5
  · exact Row060From000Slice1Cell6
  · exact Row060From000Slice1Cell7
  · exact Row060From000Slice1Cell8
  · exact Row060From000Slice1Cell9
  · exact Row060From000Slice1Cell10
  · exact Row060From000Slice1Cell11
  · exact Row060From000Slice1Cell12
  · exact Row060From000Slice1Cell13
  · exact Row060From000Slice1Cell14
  · exact Row060From000Slice1Cell15

theorem Row060From000Slice2Cell0 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (2 : Fin ((35 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (2 : Fin ((35 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (2 : Fin ((35 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (2 : Fin ((35 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice2Cell1 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (2 : Fin ((35 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (2 : Fin ((35 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (2 : Fin ((35 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (2 : Fin ((35 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice2Cell2 : Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice
    (2 : Fin ((35 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 60) (Row060From000Column (indexAfter
    (n := 95) 60 (indexFromSlice (2 : Fin ((35 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row060From000Witnesses[(indexAfter (n := 95) 60 (indexFromSlice (2 : Fin ((35 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row060From000[(indexAfter (n := 95) 60 (indexFromSlice (2 : Fin ((35 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row060From000Slice2 : ∀ j : Fin (indexSliceWidth 35 (2 : Fin ((35 + 15) / 16))),
    Row060From000Claim (indexAfter (n := 95) 60 (indexFromSlice (2 : Fin ((35 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row060From000Slice2Cell0
  · exact Row060From000Slice2Cell1
  · exact Row060From000Slice2Cell2

theorem Row060From000Tail : ∀ j : Fin 35, Row060From000Claim (indexAfter (n := 95) 60 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row060From000Slice0
  · exact Row060From000Slice1
  · exact Row060From000Slice2

theorem Row060From000Check : ∀ j : Fin 95, 60 ≤ j.val + 0 → Row060From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 60) Row060From000Tail j hupper


theorem Row060From000OK (j : Fin 95) (hupper : 60 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 60).val] = some F ∧
      decodeFlag root block.flags[(Row060From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row060From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row060From000Check j hupper)



/-- The pattern keys and flag relabelings for row 061 starting at column 000. -/
noncomputable def Row061From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07198 v12014;v10027 v13132;v1002\
    0 v13122;v09929 v13125;v09838 v13103;v09887 v13052;v09992 v13099;v06313 v09131;v06236 v09106;v\
    06341 v09148;v06278 v09106;v06369 v09148;v12579 v12999;v12583 v12955;v12561 v12980;v12530 v130\
    18;v12539 v12869;v12551 v12923;v08797 v12080;v08706 v12057;v08832 v12126;v08860 v12097;v08755 \
    v12057;v08895 v12126;v12743 v13358;v12729 v13314;v12691 v13339;v12623 v13377;v12666 v13228;v12\
    640 v13184;v12704 v13282;v01939;v01886;v01992"

/-- The serialization and relabeling witnesses for row 061 from column 000. -/
noncomputable def Row061From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07198/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove253 v12014/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove550;\
      v10027/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove255 v13132/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0004.maskMove557;v10020/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove255 v13122/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove557;v09929/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13125/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove555;v098\
      38/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove255 v13103/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0004.maskMove555;v09887/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove255 v13052/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove557;v09992/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove255 v13099/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove557;v06313/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
      ve269 v09131/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0004.maskMove567;v06236/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0002.maskMove269 v09106/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove567;v06341/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove269 v09148/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove567;v06278/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove26\
      9 v09106/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      004.maskMove569;v06369/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0002.maskMove269 v09148/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0004.maskMove569;v12579/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove275 v12999/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;v12583/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove274 v1\
      2955/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
      maskMove573;v12561/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0002.maskMove272 v12980/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0004.maskMove573;v12530/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove273 v13018/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove573;v12539/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove275 v12869\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
      Move573;v12551/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0002.maskMove273 v12923/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0004.maskMove573;v08797/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12080/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove591;v08706/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12057/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
      591;v08832/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0002.maskMove298 v12126/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0004.maskMove591;v08860/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12097/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove591;v08755/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove298 v12057/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove593;\
      v08895/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      2.maskMove298 v12126/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0004.maskMove593;v12743/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0002.maskMove302 v13358/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12729/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove302 v13314/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v126\
      91/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
      skMove301 v13339/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0004.maskMove597;v12623/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0002.maskMove301 v13377/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12666/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove301 v13228/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v12640/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
      ve302 v13184/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0004.maskMove597;v12704/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0002.maskMove302 v13282/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove597;v01939/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01886/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01992/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28"

/-- The block column at an offset from column 000 in row 061. -/
noncomputable def Row061From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 061 from column 000. -/
abbrev Row061From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 61) (Row061From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row061From000Witnesses[j.val]?.getD []) (Row061From000[j.val]?.getD ([], [])).1 = true

theorem Row061From000Slice0Cell0 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template207
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell1 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell2 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell3 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell4 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell5 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell6 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template208
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell7 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell8 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell9 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell10 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell11 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template209
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell12 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell13 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell14 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0Cell15 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (0 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice0 : ∀ j : Fin (indexSliceWidth 34 (0 : Fin ((34 + 15) / 16))),
    Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice (0 : Fin ((34 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row061From000Slice0Cell0
  · exact Row061From000Slice0Cell1
  · exact Row061From000Slice0Cell2
  · exact Row061From000Slice0Cell3
  · exact Row061From000Slice0Cell4
  · exact Row061From000Slice0Cell5
  · exact Row061From000Slice0Cell6
  · exact Row061From000Slice0Cell7
  · exact Row061From000Slice0Cell8
  · exact Row061From000Slice0Cell9
  · exact Row061From000Slice0Cell10
  · exact Row061From000Slice0Cell11
  · exact Row061From000Slice0Cell12
  · exact Row061From000Slice0Cell13
  · exact Row061From000Slice0Cell14
  · exact Row061From000Slice0Cell15

theorem Row061From000Slice1Cell0 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell1 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template210
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell2 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell3 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell4 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell5 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell6 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell7 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template211
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell8 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell9 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell10 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell11 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell12 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell13 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell14 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template212
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1Cell15 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (1 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice1 : ∀ j : Fin (indexSliceWidth 34 (1 : Fin ((34 + 15) / 16))),
    Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice (1 : Fin ((34 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row061From000Slice1Cell0
  · exact Row061From000Slice1Cell1
  · exact Row061From000Slice1Cell2
  · exact Row061From000Slice1Cell3
  · exact Row061From000Slice1Cell4
  · exact Row061From000Slice1Cell5
  · exact Row061From000Slice1Cell6
  · exact Row061From000Slice1Cell7
  · exact Row061From000Slice1Cell8
  · exact Row061From000Slice1Cell9
  · exact Row061From000Slice1Cell10
  · exact Row061From000Slice1Cell11
  · exact Row061From000Slice1Cell12
  · exact Row061From000Slice1Cell13
  · exact Row061From000Slice1Cell14
  · exact Row061From000Slice1Cell15

theorem Row061From000Slice2Cell0 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (2 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (2 : Fin ((34 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice2Cell1 : Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice
    (2 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 61) (Row061From000Column (indexAfter
    (n := 95) 61 (indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template213
      (Row061From000Witnesses[(indexAfter (n := 95) 61 (indexFromSlice (2 : Fin ((34 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row061From000[(indexAfter (n := 95) 61 (indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row061From000Slice2 : ∀ j : Fin (indexSliceWidth 34 (2 : Fin ((34 + 15) / 16))),
    Row061From000Claim (indexAfter (n := 95) 61 (indexFromSlice (2 : Fin ((34 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row061From000Slice2Cell0
  · exact Row061From000Slice2Cell1

theorem Row061From000Tail : ∀ j : Fin 34, Row061From000Claim (indexAfter (n := 95) 61 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row061From000Slice0
  · exact Row061From000Slice1
  · exact Row061From000Slice2

theorem Row061From000Check : ∀ j : Fin 95, 61 ≤ j.val + 0 → Row061From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 61) Row061From000Tail j hupper


theorem Row061From000OK (j : Fin 95) (hupper : 61 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 61).val] = some F ∧
      decodeFlag root block.flags[(Row061From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row061From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row061From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows056From000
end
