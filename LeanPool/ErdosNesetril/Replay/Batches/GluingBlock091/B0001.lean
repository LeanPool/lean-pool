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
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P064

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows008From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01387 v02164;v04103 v04601 v05622 v06556;v01329 v02085;v04085 v04577 v05559 v0647\
    9;v04108 v04606 v05594 v06521;v04359 v06753 v06759 v09297;v04353 v06746 v06746 v09277;v04335 v\
    06681 v06721 v09236;v02689 v02993;v05601 v06535 v09698 v10269;v02737 v03069;v05587 v06514 v096\
    72 v10253;v02749 v03009;v05608 v06542 v09705 v10274;v02606 v02896;v05510 v06423 v09637 v10239;\
    v05594 v06521 v09677 v10258;v07239 v09980 v12371 v12734;v07220 v09952 v12340 v12716;v07245 v09\
    966 v12358 v12723;v07225 v09826 v12352 v12613;v07232 v09917 v12347 v12684"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01387/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove13 v02164/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove29;v04103/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove47 v04601/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove74 v05622/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06556/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v01329/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02085/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v04085/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v04577/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75 v05559/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v0\
    6479/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve127;v04108/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove47 v04606/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove74 v05594/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove100 v06521/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove127;v04359/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove53 v06753/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78 v06759/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v09297/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v04353/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v06746/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v06746/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v09277\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove12\
    8;v04335/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove53 v06681/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove78 v06721/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove103 v09236/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove128;v02689/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove18 v02993/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05601/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06535/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09698/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10269/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135;v02737/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v03069/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v055\
    87/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    56 v06514/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove81 v09672/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove109 v10253/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove132;v02749/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove18 v03009/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove34;v05608/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06542/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09705/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10274/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136;v02606/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02896/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05510/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06\
    423/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e81 v09637/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove110 v10239/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove133;v05594/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove56 v06521/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove81 v09677/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove110 v10258/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v07239/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09980/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12371/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove112 v12734/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v07220/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09952/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 \
    v12340/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move111 v12716/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove137;v07245/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove57 v09966/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove82 v12358/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove111 v12723/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v07225/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09826/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12352/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12613/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v07232/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v09917/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v123\
    47/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    112 v12684/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove137"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;v15996 v16158 v16365 v16600 v16365 v16600 v18268 v18696 v16827 v21722 v1832\
      8 v22305 v18328 v22305 v25713 v25940;v04085 v04577 v05517 v06430;v15993 v16154 v16356 v1\
      6589 v16350 v16582 v18256 v18682 v16823 v21717 v18317 v22292 v18310 v22284 v25699 v25924\
      \x3bv15997 v16159 v16361 v16595 v16366 v16601 v18263 v18690 v16818 v21711 v18302 v22275 \
      v18323 v22299 v25707 v25933;v16072 v16631 v16632 v17885 v17187 v18771 v22381 v23050 v171\
      88 v22383 v18775 v23054 v19281 v26355 v26358 v30612;v16070 v16629 v16629 v17881 v17186 v\
      18770 v22380 v23048 v17186 v22380 v18770 v23048 v19280 v26354 v26354 v30610;v16067 v1661\
      9 v16625 v17875 v17169 v18740 v22360 v23014 v17181 v22368 v18757 v23033 v19269 v26320 v2\
      6330 v30589;v05601 v06535 v07670 v07973;v16362 v16597 v18266 v18694 v17151 v17371 v2018\
      9 v20452 v24585 v25219 v27590 v28407 v24967 v25419 v29163 v29307;v05587 v06514 v07684 v0\
      8046;v16360 v16594 v18261 v18688 v17148 v17367 v20187 v20455 v24584 v25217 v27589 v2840\
      5 v24965 v25422 v29193 v29337;v05608 v06542 v07695 v08006;v16363 v16598 v18267 v18695 v1\
      7152 v17372 v20190 v20457 v24586 v25220 v27591 v28408 v24968 v25423 v29171 v29315;v0551\
      0 v06423 v07643 v07903;v16349 v16581 v18255 v18681 v17137 v17354 v20169 v20439 v24565 v2\
      5195 v27559 v28371 v24935 v25396 v29144 v29277;v16361 v16595 v18262 v18689 v17150 v1736\
      9 v20182 v20450 v24573 v25204 v27568 v28381 v24959 v25417 v29184 v29328;v16819 v18327 v2\
      1714 v22304 v19919 v20263 v23565 v23759 v24574 v27584 v25206 v28400 v27672 v29796 v3230\
      7 v33274;v16815 v18322 v21708 v22298 v19915 v20257 v23560 v23752 v24570 v27582 v25201 v2\
      8397 v27669 v29792 v32303 v33269;v16820 v18325 v21712 v22301 v19917 v20260 v23562 v2375\
      5 v24577 v27587 v25208 v28403 v27671 v29795 v32305 v33272;v16816 v18301 v21710 v22274 v1\
      9906 v20239 v23549 v23731 v24571 v27567 v25203 v28380 v27639 v29758 v32269 v33231;v1681\
      7 v18316 v21709 v22291 v19911 v20252 v23555 v23746 v24563 v27558 v25193 v28370 v27648 v2\
      9768 v32279 v33242"

/-- Consecutive entries of Row013From000Witnesses, part 0. -/
noncomputable def Row013From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;v15996/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.\
    Part0001.maskMove156 v16158/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove184 v16365/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove211 v16600/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove230 v16365/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v16600/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v18268/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v18696/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v16827/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21722/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove341 v\
    18328/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove366 v22305/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove378 v18328/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove392 v22305/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove404 v25713/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove418 v25940/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove433;v04085/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v04577/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v05517/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v06430/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v15993/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158 v16154/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186 \
    v16356/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move211 v16589/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove230 v16350/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove246 v16582/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove263 v18256/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove278 v18682/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v16823/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove320 v21717/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v18317/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v22292/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v18310/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v22284\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    4 v25699/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove418 v25924/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove433;v15997/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove157 v16159/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove185 v16361/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove211 v16595/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v16366/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v16601/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v18263/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v18690/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v16818/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v217\
    11/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    342 v18302/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove366 v22275/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove378 v18323/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove392 v22299/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove404 v25707/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove418 v25933/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433;v16072/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v16631/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v16632/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v17885/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v17187/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v1\
    8771/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve265 v22381/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove279 v23050/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove299 v17188/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove322 v22383/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove345 v18775/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v23054/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v19281/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26355/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v26358/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v30612/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434;v16070/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 \
    v16629/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move189 v16629/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove213 v17881/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove232 v17186/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove248 v18770/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove265 v22380/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v23048/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v17186/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v22380/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v18770/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v23048/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v19280\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    3 v26354/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove405 v26354/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove419 v30610/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove434;v16067/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove162 v16619/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove190 v16625/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v17875/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v17169/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18740/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v22360/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v23014/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v171\
    81/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    322 v22368/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove345 v18757/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove367 v23033/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove379 v19269/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove393 v26320/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove405 v26330/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v30589/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434;v05601/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06535/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v07670/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v07973/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v16\
    362/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e167 v16597/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove194 v18266/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove217 v18694/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove235 v17151/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove251 v17371/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove267 v20189/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v20452/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v24585/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v25219/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v27590/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28407/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v\
    24967/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove395 v25419/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove409 v29163/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove422 v29307/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove437;v05587/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove63 v06514/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v07684/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08046/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v16360/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v16594/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v18261/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v18688/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 \
    v17148/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move251 v17367/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove267 v20187/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove283 v20455/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove302 v24584/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove325 v25217/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v27589/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28405/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24965/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25422/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v29193/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29337\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    7;v05608/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove63 v06542/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove117 v07695/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove146 v08006/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove151;v16363/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove167 v16598/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v18267/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v18695/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17152/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17372/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v20190/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v2045\
    7/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    04 v24586/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove325 v25220/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove349 v27591/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove369 v28408/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove382 v24968/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove395 v25423/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v29171/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29315/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437;v05510/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06423/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v07643/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v079\
    03/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    151"

/-- Consecutive entries of Row013From000Witnesses, part 1. -/
noncomputable def Row013From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16349/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove167 v16581/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove194 v18255/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove218 v18681/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove236 v17137/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove251 v17354/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v20169/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v20439/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v24565/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v25195/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v27559/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v2\
    8371/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve382 v24935/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove395 v25396/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove408 v29144/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove422 v29277/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove437;v16361/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v16595/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v18262/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v18689/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v17150/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17369/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v20182/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 \
    v20450/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move302 v24573/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove326 v25204/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove350 v27568/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove369 v28381/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove382 v24959/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25417/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v29184/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29328/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437;v16819/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171 v18327/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v21714\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    2 v22304/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove239 v19919/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove255 v20263/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove270 v23565/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove287 v23759/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove307 v24574/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v27584/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v25206/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v28400/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27672/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v29796/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v323\
    07/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    424 v33274/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove440;v16815/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove170 v18322/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove197 v21708/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove221 v22298/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove239 v19915/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v20257/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v23560/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v23752/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v24570/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v27582/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v2\
    5201/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve371 v28397/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove384 v27669/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove398 v29792/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove411 v32303/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove424 v33269/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove440;v16820/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v18325/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v21712/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v22301/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v19917/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v20260/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 \
    v23562/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move286 v23755/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove307 v24577/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove329 v27587/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove352 v25208/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove371 v28403/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27671/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v29795/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v32305/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33272/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440;v16816/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v18301\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    7 v21710/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove221 v22274/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove239 v19906/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove254 v20239/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove270 v23549/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove286 v23731/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v24571/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v27567/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v25203/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v28380/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27639/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v297\
    58/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    411 v32269/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove424 v33231/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove440;v16817/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove171 v18316/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove197 v21709/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove222 v22291/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v19911/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v20252/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v23555/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v23746/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v24563/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v2\
    7558/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve352 v25193/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove371 v28370/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove384 v27648/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove398 v29768/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove411 v32279/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33242/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template31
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block091.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows008From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v01308 v02064;v04078 v04570 v05503 v06416;v04085 v04577 v05510 v06423;v04348 v06\
    695 v06702 v09216;v04335 v06681 v06681 v09196;v04329 v06667 v06674 v09190;v02673 v02972;v0556\
    6 v06493 v09658 v10246;v02661 v03048;v05552 v06472 v09630 v10232;v02695 v02967;v05573 v06500 v\
    09665 v10245;v02585 v02875;v05503 v06416 v09623 v10225;v05559 v06479 v09637 v10239;v07268 v099\
    03 v12406 v12668;v07232 v09875 v12347 v12663;v07274 v09889 v12388 v12670;v07232 v09812 v12347 \
    v12599;v07256 v09868 v12382 v12656"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v01308/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove13 v02064/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove29;v04078/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove47 v04570/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove74 v05503/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06416/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v04085/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v04577/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76 v05510/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06423/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127;v04348\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    2 v06695/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove77 v06702/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove103 v09216/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove128;v04335/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove52 v06681/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove77 v06681/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v09196/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v04329/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v06667/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77 v06674/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v09190/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128;v02673/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v0\
    2972/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve33;v05566/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove56 v06493/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove81 v09658/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove109 v10246/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove132;v02661/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove17 v03048/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v05552/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06472/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09630/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v10232/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132;v02695/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02967/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v\
    05573/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove56 v06500/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove81 v09665/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove109 v10245/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove134;v02585/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove17 v02875/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove33;v05503/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06416/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09623/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v10225/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133;v05559/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v06479/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v09637/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    9 v10239/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove132;v07268/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove57 v09903/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove82 v12406/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove111 v12668/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove138;v07232/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09875/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12347/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12663/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137;v07274/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v09889/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12388/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v1\
    2670/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve137;v07232/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove59 v09812/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove82 v12347/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove113 v12599/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove137;v07256/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove57 v09868/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v12382/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove111 v12656/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;;;;;v15992 v16153 v16348 v16580 v16348 v16580 v18253 v18679 v16822 v21716 v18308 v2\
    2282 v18308 v22282 v25696 v25921;v15993 v16154 v16349 v16581 v16356 v16589 v18255 v18681 v1681\
    7 v21709 v18299 v22272 v18316 v22291 v25698 v25923;v16069 v16621 v16622 v17872 v17182 v18750 v\
    22369 v23026 v17184 v22372 v18754 v23030 v19277 v26348 v26351 v30601;v16067 v16619 v16619 v178\
    69 v17181 v18749 v22368 v23024 v17181 v22368 v18749 v23024 v19276 v26347 v26347 v30599;v16066 \
    v16617 v16618 v17868 v17168 v18737 v22358 v23011 v17180 v22366 v18747 v23022 v19268 v26319 v26\
    329 v30587;v05566 v06493 v07664 v07966;v16357 v16591 v18259 v18686 v17145 v17364 v20177 v2044\
    5 v24580 v25213 v27577 v28392 v24954 v25412 v29160 v29304;v05552 v06472 v07660 v08033;v16355 v\
    16588 v18254 v18680 v17143 v17361 v20176 v20443 v24579 v25211 v27576 v28390 v24952 v25410 v291\
    78 v29322;v05573 v06500 v07671 v07999;v16358 v16592 v18260 v18687 v17146 v17365 v20178 v20446 \
    v24581 v25214 v27578 v28393 v24955 v25413 v29168 v29312;v05503 v06416 v07636 v07896;v16348 v16\
    580 v18253 v18679 v17136 v17353 v20167 v20437 v24564 v25194 v27557 v28369 v24933 v25394 v2914\
    1 v29274;v16356 v16589 v18255 v18681 v17144 v17362 v20175 v20442 v24572 v25202 v27566 v28379 v\
    24951 v25409 v29176 v29320;v16825 v18314 v21721 v22289 v19914 v20250 v23559 v23744 v24580 v275\
    77 v25213 v28392 v27666 v29781 v32292 v33257;v16817 v18309 v21709 v22283 v19911 v20246 v23555 \
    v23739 v24572 v27575 v25202 v28389 v27663 v29777 v32288 v33252;v16826 v18312 v21718 v22286 v19\
    912 v20248 v23556 v23741 v24583 v27580 v25215 v28395 v27665 v29780 v32290 v33255;v16817 v1829\
    9 v21709 v22272 v19905 v20237 v23548 v23729 v24572 v27566 v25202 v28379 v27638 v29756 v32267 v\
    33229;v16822 v18308 v21716 v22282 v19910 v20245 v23554 v23738 v24564 v27557 v25194 v28369 v276\
    47 v29766 v32277 v33240"

/-- Consecutive entries of Row015From000Witnesses, part 0. -/
noncomputable def Row015From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;v15992/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Move\
    s.Part0001.maskMove156 v16153/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove184 v16348/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove211 v16580/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v16348/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove246 v16580/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove263 v18253/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v18679/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v16822/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21716/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    1 v18308/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove366 v22282/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove378 v18308/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove392 v22282/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove404 v25696/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove418 v25921/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433;v15993/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v16154/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187 v16349/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v16581/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v16356/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v165\
    89/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    264 v18255/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove277 v18681/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove297 v16817/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove319 v21709/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove342 v18299/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove366 v22272/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v18316/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v22291/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v25698/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v25923/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432;v16069/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v1\
    6621/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve189 v16622/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove213 v17872/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove232 v17182/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove248 v18750/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove265 v22369/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v23026/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v17184/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v22372/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v18754/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v23030/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v19277/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 \
    v26348/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move405 v26351/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove419 v30601/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove434;v16067/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove161 v16619/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove189 v16619/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v17869/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v17181/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18749/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v22368/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v23024/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v17181\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    1 v22368/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove344 v18749/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove367 v23024/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove379 v19276/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove393 v26347/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove405 v26347/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v30599/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434;v16066/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v16617/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v16618/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v17868/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v171\
    68/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    248 v18737/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove265 v22358/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove279 v23011/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove299 v17180/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove321 v22366/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove344 v18747/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v23022/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v19268/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26319/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v26329/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v30587/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434;v0\
    5566/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve63 v06493/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove117 v07664/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove146 v07966/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove151;v16357/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove167 v16591/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove194 v18259/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v18686/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17145/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17364/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v20177/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v20445/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v\
    24580/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove325 v25213/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove349 v27577/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove369 v28392/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove382 v24954/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove395 v25412/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v29160/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29304/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437;v05552/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06472/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v07660/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08033/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;\
    v16355/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move167 v16588/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove194 v18254/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove217 v18680/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove235 v17143/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove251 v17361/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v20176/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v20443/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v24579/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v25211/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v27576/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28390\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    2 v24952/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove395 v25410/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove408 v29178/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove422 v29322/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove437;v05573/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove63 v06500/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v07671/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v07999/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v16358/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v16592/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v18260/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v1868\
    7/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    35 v17146/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove251 v17365/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove267 v20178/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove283 v20446/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove302 v24581/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove325 v25214/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v27578/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28393/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24955/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25413/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v29168/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29\
    312/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e437;v05503/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove63 v06416/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove117 v07636/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove144 v07896/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove151;v16348/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove167 v16580/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v18253/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v18679/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v17136/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17353/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v20167/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v2\
    0437/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve302 v24564/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove325 v25194/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove349 v27557/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove369 v28369/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove382 v24933/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25394/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v29141/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29274/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437"

/-- Consecutive entries of Row015From000Witnesses, part 1. -/
noncomputable def Row015From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16356/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v16589/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195 v18255/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 \
    v18681/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move235 v17144/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove251 v17362/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove267 v20175/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove283 v20442/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove302 v24572/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v25202/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v27566/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28379/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24951/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25409/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v29176\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    2 v29320/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove437;v16825/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove170 v18314/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove197 v21721/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove221 v22289/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove239 v19914/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v20250/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v23559/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v23744/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v24580/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v27577/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v252\
    13/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    371 v28392/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove384 v27666/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove398 v29781/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove411 v32292/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove424 v33257/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove440;v16817/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v18309/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v21709/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v22283/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v19911/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v20246/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v2\
    3555/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve286 v23739/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove307 v24572/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove329 v27575/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove352 v25202/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove371 v28389/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27663/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v29777/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v32288/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33252/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440;v16826/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v18312/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 \
    v21718/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move221 v22286/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove239 v19912/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove254 v20248/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove270 v23556/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove286 v23741/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v24583/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v27580/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v25215/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v28395/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27665/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v29780\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    1 v32290/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove424 v33255/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove440;v16817/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove172 v18299/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove197 v21709/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove223 v22272/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v19905/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v20237/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v23548/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v23729/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v24572/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v275\
    66/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    352 v25202/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove372 v28379/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove384 v27638/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove398 v29756/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove411 v32267/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove424 v33229/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440;v16822/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v18308/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v21716/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v22282/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v19910/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v2\
    0245/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve270 v23554/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove286 v23738/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove307 v24564/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove329 v27557/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove352 v25194/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v28369/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27647/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v29766/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v32277/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33240/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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

end EN.Certificate.ReplayGluingRows.Block091.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows016From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v15997 v16159 v16361 v16595 v16361 v16595 v18262 v18689 v16816 v21710 v18301 v\
    22274 v18301 v22274 v25706 v25932;v16072 v16631 v16632 v17885 v17176 v18765 v22376 v23043 v171\
    77 v22378 v18769 v23047 v19263 v26340 v26343 v30607;v16071 v16630 v16630 v17882 v17175 v18764 \
    v22375 v23041 v17175 v22375 v18764 v23041 v19262 v26339 v26339 v30605;v16067 v16619 v16625 v17\
    875 v17167 v18739 v22359 v23013 v17174 v22367 v18756 v23032 v19260 v26318 v26328 v30588;v0562\
    9 v06570 v07670 v07973;v16367 v16603 v18269 v18698 v17151 v17371 v20189 v20452 v24574 v25206 v\
    27584 v28400 v24946 v25404 v29162 v29306;v05594 v06521 v07690 v08052;v16361 v16595 v18263 v186\
    90 v17149 v17368 v20188 v20456 v24573 v25204 v27583 v28398 v24944 v25401 v29189 v29333;v05636 \
    v06577 v07699 v08013;v16368 v16604 v18270 v18699 v17153 v17373 v20191 v20458 v24575 v25207 v27\
    585 v28401 v24947 v25405 v29170 v29314;v05517 v06430 v07643 v07903;v16350 v16582 v18256 v1868\
    2 v17137 v17354 v20169 v20439 v24563 v25193 v27558 v28370 v24932 v25393 v29143 v29276;v16366 v\
    16601 v18263 v18690 v17150 v17369 v20182 v20450 v24571 v25203 v27567 v28380 v24943 v25400 v291\
    83 v29327;v16828 v18332 v21725 v22310 v19919 v20263 v23565 v23759 v24585 v27590 v25219 v28407 \
    v27659 v29789 v32300 v33266;v16818 v18323 v21711 v22299 v19916 v20258 v23561 v23753 v24573 v27\
    583 v25204 v28398 v27656 v29785 v32296 v33261;v16829 v18330 v21723 v22307 v19918 v20261 v2356\
    3 v23756 v24588 v27593 v25221 v28410 v27658 v29788 v32298 v33264;v16818 v18302 v21711 v22275 v\
    19906 v20239 v23549 v23731 v24573 v27568 v25204 v28381 v27637 v29757 v32268 v33230;v16823 v183\
    17 v21717 v22292 v19911 v20252 v23555 v23746 v24565 v27559 v25195 v28371 v27646 v29767 v32278 \
    v33241"

/-- Consecutive entries of Row016From000Witnesses, part 0. -/
noncomputable def Row016From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;v15997/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMov\
    es.Part0001.maskMove160 v16159/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove188 v16361/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove212 v16595/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v16361/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove247 v16595/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v18262/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove278 v18689/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v16816/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v21710\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    1 v18301/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove366 v22274/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove378 v18301/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove392 v22274/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove404 v25706/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove418 v25932/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433;v16072/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v16631/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191 v16632/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v17885/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v17176/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v187\
    65/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    265 v22376/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove279 v23043/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove299 v17177/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove322 v22378/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove345 v18769/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove367 v23047/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v19263/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26340/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove405 v26343/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v30607/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434;v16071/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v1\
    6630/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve189 v16630/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove213 v17882/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove232 v17175/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove248 v18764/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove265 v22375/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v23041/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v17175/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove321 v22375/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v18764/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove367 v23041/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v19262/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 \
    v26339/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move405 v26339/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove419 v30605/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove434;v16067/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove163 v16619/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove191 v16625/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v17875/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v17167/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v18739/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v22359/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v23013/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v17174\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    2 v22367/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove345 v18756/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove367 v23032/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove379 v19260/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove393 v26318/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove405 v26328/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v30588/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434;v05629/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06570/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v07670/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v07973/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v1636\
    7/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    67 v16603/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove194 v18269/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove218 v18698/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove236 v17151/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove252 v17371/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove268 v20189/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v20452/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove305 v24574/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v25206/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v27584/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28400/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24\
    946/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e395 v25404/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove408 v29162/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove422 v29306/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove437;v05594/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove63 v06521/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove117 v07690/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08052/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v16361/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v16595/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v18263/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v18690/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v1\
    7149/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve251 v17368/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove267 v20188/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove283 v20456/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove302 v24573/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove325 v25204/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v27583/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28398/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v24944/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25401/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v29189/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29333/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437;\
    v05636/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move63 v06577/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove117 v07699/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove146 v08013/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove151;v16368/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove167 v16604/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v18270/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v18699/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v17153/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v17373/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v20191/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v20458/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    4 v24575/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove325 v25207/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove349 v27585/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove369 v28401/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove382 v24947/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove395 v25405/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v29170/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29314/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437;v05517/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v06430/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v07643/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v0790\
    3/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    52;v16350/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove167 v16582/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove194 v18256/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove218 v18682/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove236 v17137/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove252 v17354/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v20169/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v20439/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v24563/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v25193/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v27558/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v28\
    370/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e382 v24932/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove395 v25393/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove408 v29143/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove422 v29276/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove437;v16366/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove167 v16601/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v18263/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v18690/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v17150/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v17369/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v20182/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v\
    20450/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove303 v24571/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove325 v25203/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove349 v27567/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove369 v28380/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove382 v24943/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v25400/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v29183/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29327/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437"

/-- Consecutive entries of Row016From000Witnesses, part 1. -/
noncomputable def Row016From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16828/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171 v18332/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v21725/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    2 v22310/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove239 v19919/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove257 v20263/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove271 v23565/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove289 v23759/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove308 v24585/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v27590/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v25219/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v28407/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27659/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v29789/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v323\
    00/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    424 v33266/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove440;v16818/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove170 v18323/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove197 v21711/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove221 v22299/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove239 v19916/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v20258/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v23561/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v23753/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v24573/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v27583/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v2\
    5204/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve371 v28398/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove384 v27656/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove398 v29785/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove411 v32296/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove424 v33261/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove440;v16829/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v18330/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v21723/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v22307/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v19918/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v20261/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 \
    v23563/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move288 v23756/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove308 v24588/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove329 v27593/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove352 v25221/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove371 v28410/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27658/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v29788/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v32298/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33264/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440;v16818/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v18302\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    7 v21711/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove223 v22275/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove239 v19906/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove256 v20239/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove271 v23549/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove288 v23731/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v24573/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v27568/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v25204/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v28381/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove384 v27637/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove398 v297\
    57/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    411 v32268/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove424 v33230/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove440;v16823/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove171 v18317/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove197 v21717/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove222 v22292/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove239 v19911/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v20252/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v23555/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v23746/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v24565/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v2\
    7559/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve352 v25195/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove371 v28371/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove384 v27646/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove398 v29767/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove411 v32278/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33241/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove440"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0000.template30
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template32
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template33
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template34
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template35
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
    ";;;;;;;;;;;;;;;;;v16116 v17411 v17412 v19832 v17412 v19832 v24425 v27224 v17415 v24426 v19837 \
    v27226 v19837 v27226 v27231 v36978;v16114 v17407 v17407 v19827 v17408 v19828 v24422 v27219 v17\
    408 v24422 v19828 v27219 v19829 v27220 v27220 v36974;v16112 v17396 v17402 v19814 v17397 v1980\
    7 v24417 v27202 v17404 v24418 v19823 v27212 v19817 v27204 v27214 v36970;v07834 v10648 v10655 v\
    11338;v17191 v18779 v25009 v27367 v18780 v19792 v28636 v29329 v25010 v28638 v35075 v37375 v273\
    69 v29331 v37377 v37593;v07774 v10613 v10620 v11466;v17177 v18768 v24999 v27356 v18769 v19783 \
    v28630 v29316 v25001 v28632 v35063 v37362 v27360 v29318 v37364 v37596;v07860 v10697 v10704 v11\
    419;v17195 v18786 v25012 v27368 v18787 v19799 v28645 v29338 v25014 v28647 v35082 v37380 v2737\
    2 v29340 v37382 v37597;v07742 v10466 v10473 v11299;v17171 v18744 v24992 v27344 v18745 v19767 v\
    28596 v29278 v24993 v28598 v35057 v37324 v27346 v29280 v37326 v37575;v17188 v18774 v25000 v273\
    58 v18775 v19788 v28623 v29308 v25001 v28625 v35050 v37354 v27360 v29310 v37356 v37592;v17494 \
    v20304 v25260 v28821 v20308 v21227 v32412 v33653 v25261 v32413 v34823 v38598 v28827 v33657 v38\
    599 v40459;v17486 v20292 v25242 v28807 v20293 v21214 v32399 v33630 v25243 v32400 v34811 v3858\
    0 v28809 v33632 v38581 v40444;v17495 v20306 v25262 v28824 v20310 v21223 v32408 v33648 v25265 v\
    32409 v34832 v38593 v28833 v33650 v38594 v40456;v17486 v20279 v25242 v28780 v20280 v21193 v323\
    76 v33592 v25243 v32377 v34811 v38542 v28782 v33594 v38543 v40419;v17491 v20298 v25250 v28799 \
    v20300 v21209 v32386 v33613 v25251 v32387 v34804 v38553 v28801 v33615 v38554 v40427"

/-- Consecutive entries of Row017From000Witnesses, part 0. -/
noncomputable def Row017From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;v16116/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMo\
    ves.Part0001.maskMove165 v17411/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove192 v17412/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove216 v19832/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v17412/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19832/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v24425/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v27224/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v17415/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v2442\
    6/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    46 v19837/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove368 v27226/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove380 v19837/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove394 v27226/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove407 v27231/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove420 v36978/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435;v16114/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v17407/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v17407/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v19827/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v17408/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v19\
    828/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e266 v24422/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove280 v27219/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove300 v17408/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove323 v24422/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove346 v19828/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove368 v27219/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v19829/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v27220/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove406 v27220/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v36974/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435;v16112/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v\
    17396/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove193 v17402/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove216 v19814/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove234 v17397/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove250 v19807/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove266 v24417/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v27202/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v17404/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v24418/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v19823/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v27212/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v19817/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    4 v27204/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove407 v27214/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove421 v36970/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove436;v07834/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove64 v10648/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove118 v10655/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v11338/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v17191/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18779/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v25009/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27367/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v1878\
    0/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    53 v19792/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove269 v28636/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove285 v29329/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove306 v25010/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove328 v28638/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove351 v35075/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v37375/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v27369/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v29331/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v37377/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v37593/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439;v07\
    774/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e64 v10613/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove118 v10620/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove148 v11466/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove153;v17177/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove169 v18768/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove196 v24999/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27356/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v18769/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v19783/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v28630/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v29316/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v2\
    5001/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve327 v28632/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove351 v35063/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove370 v37362/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove383 v27360/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove396 v29318/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v37364/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v37596/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438;v07860/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10697/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v10704/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v11419/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v\
    17195/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove169 v18786/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove196 v25012/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove219 v27368/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove237 v18787/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove253 v19799/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v28645/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v29338/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v25014/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v28647/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v35082/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v37380/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove38\
    3 v27372/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove397 v29340/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove410 v37382/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove423 v37597/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove439;v07742/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove64 v10466/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v10473/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v11299/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v17171/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18744/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v24992/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v2734\
    4/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    38 v18745/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove253 v19767/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove269 v28596/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove285 v29278/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove306 v24993/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove328 v28598/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v35057/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v37324/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v27346/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v29280/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v37326/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v37\
    575/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e438;v17188/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove169 v18774/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove196 v25000/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove220 v27358/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove238 v18775/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove253 v19788/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v28623/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v29308/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v25001/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v28625/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v35050/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v\
    37354/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove383 v27360/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove397 v29310/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove410 v37356/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove423 v37592/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove438;v17494/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v20304/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v25260/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v28821/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v20308/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v21227/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v32412/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    0 v33653/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove309 v25261/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove332 v32413/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove354 v34823/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove373 v38598/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove385 v28827/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33657/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v38599/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v40459/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441"

/-- Consecutive entries of Row017From000Witnesses, part 1. -/
noncomputable def Row017From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v17486/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v20292/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v252\
    42/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    224 v28807/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove240 v20293/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove258 v21214/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove272 v32399/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove290 v33630/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove309 v25243/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v32400/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v34811/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v38580/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v28809/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33632/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v3\
    8581/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve425 v40444/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove441;v17495/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove173 v20306/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove198 v25262/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove224 v28824/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v20310/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v21223/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v32408/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v33648/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v25265/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v32409/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 \
    v34832/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move373 v38593/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove385 v28833/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove399 v33650/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove412 v38594/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove425 v40456/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove441;v17486/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176 v20279/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v25242/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v28780/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v20280/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v21193\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    2 v32376/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove290 v33592/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove309 v25243/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove333 v32377/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove353 v34811/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove374 v38542/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v28782/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33594/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v38543/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v40419/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441;v17491/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v202\
    98/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    199 v25250/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove225 v28799/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove240 v20300/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove259 v21209/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove272 v32386/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove291 v33613/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v25251/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v32387/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v34804/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v38553/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v28801/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v3\
    3615/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve412 v38554/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove425 v40427/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove441"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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

end EN.Certificate.ReplayGluingRows.Block091.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows016From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v16113 v17406 v17406 v19826 v17406 v19826 v24421 v27218 v17406 v24421 v1982\
    6 v27218 v19826 v27218 v27218 v36973;v16110 v17394 v17401 v19813 v17394 v19805 v24415 v27200 v\
    17401 v24415 v19821 v27210 v19813 v27200 v27210 v36967;v07767 v10592 v10592 v11331;v17176 v187\
    65 v25000 v27358 v18765 v19780 v28627 v29313 v25000 v28627 v35062 v37360 v27358 v29313 v37360 \
    v37591;v07754 v10585 v10585 v11459;v17173 v18763 v24996 v27353 v18763 v19778 v28626 v29311 v24\
    996 v28626 v35060 v37358 v27353 v29311 v37358 v37594;v07780 v10606 v10606 v11412;v17178 v1876\
    7 v25003 v27359 v18767 v19782 v28629 v29315 v25003 v28629 v35065 v37361 v27359 v29315 v37361 v\
    37595;v07722 v10438 v10438 v11292;v17167 v18739 v24989 v27340 v18739 v19762 v28592 v29273 v249\
    89 v28592 v35054 v37320 v27340 v29273 v37320 v37574;v17175 v18764 v24997 v27354 v18764 v19779 \
    v28619 v29303 v24997 v28619 v35047 v37350 v27354 v29303 v37350 v37589;v17486 v20293 v25242 v28\
    808 v20293 v21215 v32399 v33631 v25242 v32399 v34809 v38577 v28808 v33631 v38577 v40442;v1748\
    3 v20290 v25238 v28805 v20290 v21211 v32396 v33626 v25238 v32396 v34806 v38574 v28805 v33626 v\
    38574 v40439;v17487 v20295 v25244 v28811 v20295 v21213 v32398 v33629 v25244 v32398 v34812 v385\
    76 v28811 v33629 v38576 v40441;v17484 v20277 v25240 v28778 v20277 v21190 v32373 v33588 v25240 \
    v32373 v34807 v38536 v28778 v33588 v38536 v40414;v17485 v20291 v25239 v28797 v20291 v21206 v32\
    382 v33609 v25239 v32382 v34800 v38547 v28797 v33609 v38547 v40422"

/-- Consecutive entries of Row018From000Witnesses, part 0. -/
noncomputable def Row018From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v16113/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askM\
    oves.Part0001.maskMove164 v17406/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove192 v17406/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove215 v19826/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v17406/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v19826/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v24421/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v27218/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v17406/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v244\
    21/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    347 v19826/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove368 v27218/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove380 v19826/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove394 v27218/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove407 v27218/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove420 v36973/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435;v16110/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v17394/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v17401/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v19813/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v17394/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v1\
    9805/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve266 v24415/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove282 v27200/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove301 v17401/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove324 v24415/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove348 v19821/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v27210/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v19813/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove394 v27200/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v27210/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v36967/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove436;v07767/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v\
    10592/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove118 v10592/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove148 v11331/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove153;v17176/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove169 v18765/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove196 v25000/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27358/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v18765/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v19780/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v28627/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v29313/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v25000/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    7 v28627/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove351 v35062/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove370 v37360/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove383 v27358/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove396 v29313/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove410 v37360/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v37591/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439;v07754/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10585/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v10585/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v11459/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v1717\
    3/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    69 v18763/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove196 v24996/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove219 v27353/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove237 v18763/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove253 v19778/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove269 v28626/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v29311/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v24996/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v28626/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v35060/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v37358/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v27\
    353/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e396 v29311/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove410 v37358/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove423 v37594/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove438;v07780/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove64 v10606/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove118 v10606/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v11412/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v17178/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18767/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v25003/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27359/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v1\
    8767/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve253 v19782/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove269 v28629/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove285 v29315/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove306 v25003/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove327 v28629/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v35065/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v37361/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v27359/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v29315/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v37361/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v37595/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439;\
    v07722/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move64 v10438/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove118 v10438/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove148 v11292/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove153;v17167/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove169 v18739/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v24989/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v27340/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v18739/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v19762/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v28592/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v29273/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    6 v24989/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove328 v28592/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove351 v35054/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove370 v37320/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove383 v27340/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove397 v29273/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v37320/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v37574/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438;v17175/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18764/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v24997/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v273\
    54/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    238 v18764/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove253 v19779/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove269 v28619/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove285 v29303/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove306 v24997/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove328 v28619/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v35047/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v37350/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v27354/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 v29303/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v37350/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v3\
    7589/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve438;v17486/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove175 v20293/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove199 v25242/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove225 v28808/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove240 v20293/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v21215/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v32399/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v33631/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v25242/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v32399/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v34809/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 \
    v38577/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move385 v28808/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove399 v33631/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove412 v38577/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove425 v40442/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove441;v17483/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v20290/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v25238/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v28805/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v20290/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v21211/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v32396\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    0 v33626/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove309 v25238/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove331 v32396/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove353 v34806/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove373 v38574/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove385 v28805/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33626/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v38574/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v40439/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441"

/-- Consecutive entries of Row018From000Witnesses, part 1. -/
noncomputable def Row018From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v17487/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v20295/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v252\
    44/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    224 v28811/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove240 v20295/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove258 v21213/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove272 v32398/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove290 v33629/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove309 v25244/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v32398/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v34812/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v38576/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v28811/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33629/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v3\
    8576/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve425 v40441/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove441;v17484/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove173 v20277/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove198 v25240/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove224 v28778/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v20277/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v21190/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v32373/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v33588/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v25240/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v32373/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 \
    v34807/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move373 v38536/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove385 v28778/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove399 v33588/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove412 v38536/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove425 v40414/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove441;v17485/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175 v20291/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v25239/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v28797/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v20291/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove259 v21206\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    2 v32382/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove291 v33609/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove309 v25239/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove332 v32382/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove354 v34800/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove373 v38547/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v28797/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33609/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v38547/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v40422/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
    ";;;;;;;;;;;;;;;;;;;v16109 v17392 v17393 v19803 v17393 v19803 v24413 v27197 v17400 v24414 v1981\
    2 v27199 v19812 v27199 v27209 v36966;v07800 v10501 v10550 v11325;v17182 v18750 v24992 v27344 v\
    18758 v19772 v28603 v29286 v25005 v28612 v35068 v37333 v27350 v29296 v37343 v37582;v07761 v104\
    94 v10543 v11439;v17174 v18748 v24988 v27339 v18756 v19770 v28602 v29284 v24998 v28611 v35061 \
    v37331 v27348 v29294 v37341 v37579;v07821 v10515 v10564 v11406;v17185 v18752 v24995 v27345 v18\
    760 v19775 v28605 v29288 v25007 v28614 v35073 v37334 v27351 v29298 v37344 v37583;v07729 v1042\
    4 v10431 v11286;v17168 v18737 v24987 v27337 v18738 v19761 v28589 v29270 v24990 v28590 v35055 v\
    37317 v27338 v29271 v37318 v37572;v17181 v18749 v24989 v27340 v18757 v19771 v28601 v29283 v249\
    98 v28610 v35048 v37330 v27348 v29293 v37340 v37578;v17491 v20287 v25250 v28791 v20300 v21204 \
    v32386 v33604 v25255 v32393 v34815 v38560 v28815 v33623 v38569 v40434;v17485 v20284 v25239 v28\
    788 v20291 v21198 v32382 v33599 v25241 v32390 v34808 v38557 v28806 v33618 v38566 v40430;v1749\
    2 v20289 v25252 v28794 v20302 v21201 v32384 v33602 v25257 v32392 v34820 v38559 v28818 v33621 v\
    38568 v40433;v17485 v20276 v25239 v28776 v20278 v21188 v32371 v33585 v25241 v32372 v34808 v385\
    34 v28779 v33587 v38535 v40413;v17489 v20285 v25247 v28787 v20297 v21197 v32380 v33597 v25248 \
    v32381 v34801 v38545 v28798 v33608 v38546 v40421"

/-- Consecutive entries of Row019From000Witnesses, part 0. -/
noncomputable def Row019From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v16109/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    Mask\
    Moves.Part0001.maskMove165 v17392/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove192 v17393/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove216 v19803/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v17393/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove250 v19803/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v24413/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v27197/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v17400/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove323 v24\
    414/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e346 v19812/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove368 v27199/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove380 v19812/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove394 v27199/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove407 v27209/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove420 v36966/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove435;v07800/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10501/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v10550/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v11325/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v17182/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v1\
    8750/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve196 v24992/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove219 v27344/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove237 v18758/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove253 v19772/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove269 v28603/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v29286/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v25005/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v28612/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v35068/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v37333/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v27350/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove397 \
    v29296/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move410 v37343/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove423 v37582/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove438;v07761/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove64 v10494/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove118 v10543/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v11439/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v17174/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v18748/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v24988/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27339/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v18756/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    3 v19770/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove269 v28602/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove285 v29284/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove306 v24998/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove327 v28611/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove351 v35061/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v37331/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v27348/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v29294/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v37341/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v37579/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438;v078\
    21/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    64 v10515/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove118 v10564/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove148 v11406/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove153;v17185/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove169 v18752/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove196 v24995/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27345/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v18760/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v19775/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v28605/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v29288/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v25\
    007/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e328 v28614/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove351 v35073/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove370 v37334/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove383 v27351/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove397 v29298/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove410 v37344/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v37583/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438;v07729/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v10424/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v10431/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v11286/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153;v1\
    7168/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve169 v18737/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove196 v24987/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove220 v27337/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove238 v18738/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove253 v19761/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v28589/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v29270/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v24990/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v28590/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v35055/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v37317/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 \
    v27338/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move397 v29271/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove410 v37318/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove423 v37572/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove438;v17181/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove169 v18749/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v24989/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v27340/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v18757/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v19771/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v28601/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v29283\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    6 v24998/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove328 v28610/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove351 v35048/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove370 v37330/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove383 v27348/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove397 v29293/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove410 v37340/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v37578/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438;v17491/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174 v20287/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v25250/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v287\
    91/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    240 v20300/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove258 v21204/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove272 v32386/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove290 v33604/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove309 v25255/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove332 v32393/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v34815/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v38560/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v28815/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33623/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v38569/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v4\
    0434/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve441;v17485/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove173 v20284/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove198 v25239/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove224 v28788/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove240 v20291/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v21198/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v32382/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v33599/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v25241/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove331 v32390/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v34808/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 \
    v38557/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move385 v28806/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove399 v33618/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove412 v38566/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove425 v40430/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove441;v17492/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v20289/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v25252/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v28794/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v20302/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v21201/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v32384\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    0 v33602/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove309 v25257/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove331 v32392/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove353 v34820/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove373 v38559/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove385 v28818/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33621/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v38568/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v40433/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441"

/-- Consecutive entries of Row019From000Witnesses, part 1. -/
noncomputable def Row019From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v17485/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176 v20276/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v252\
    39/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    226 v28776/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove240 v20278/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove258 v21188/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove272 v32371/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove290 v33585/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove309 v25241/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v32372/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v34808/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v38534/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove385 v28779/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove399 v33587/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v3\
    8535/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve425 v40413/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove441;v17489/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove174 v20285/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove199 v25247/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove224 v28787/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove240 v20297/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove258 v21197/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v32380/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v33597/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v25248/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove332 v32381/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 \
    v34801/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move373 v38545/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove385 v28798/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove399 v33608/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove412 v38546/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove425 v40421/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove441"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template36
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template37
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template38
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template39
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

end EN.Certificate.ReplayGluingRows.Block091.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows016From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v03239 v03485;v08477 v09087 v10577 v10870;v03251 v03497;v08417 v09001 v105\
    56 v10849;v03181 v03427;v08464 v09074 v10570 v10863;v03185 v03431;v08391 v08969 v10549 v10842;\
    v08437 v09027 v10563 v10856;v10043 v13118 v12721 v13303;v09847 v13081 v12638 v13310;v10022 v13\
    124 v12732 v13316;v09973 v13081 v12727 v13310;v09938 v13114 v12702 v13297"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v03239/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove19 v03485/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove35;v08477/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove60 v09087/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10577/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10870/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v03251/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03497/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v08417/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v09001/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v1\
    0556/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve114 v10849/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove139;v03181/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove20 v03427/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove36;v08464/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove61 v09074/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove84 v10570/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10863/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v03185/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03431/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove38;v08391/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v08969/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10549/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 \
    v10842/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move139;v08437/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove60 v09027/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove83 v10563/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove114 v10856/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove139;v10043/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13118/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v12721/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v13303/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09847/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13081/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12638/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v133\
    10/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    141;v10022/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove62 v13124/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove87 v12732/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove116 v13316/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove141;v09973/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove62 v13081/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v12727/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v13310/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142;v09938/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13114/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v12702/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13297/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;v17719 v17850 v19191 v19719 v19191 v19719 v21163 v21274 v32541 v32576 v32\
    741 v32819 v32741 v32819 v33963 v34014;v08417 v09001 v10682 v10915;v17709 v17836 v19166 v1968\
    6 v19169 v19689 v21145 v21268 v32543 v32578 v32744 v32822 v32762 v32840 v33966 v34017;v08464 v\
    09074 v10528 v10822;v17717 v17848 v19190 v19718 v19187 v19715 v21159 v21269 v32536 v32571 v327\
    40 v32818 v32733 v32811 v33957 v34008;v08391 v08969 v10472 v10792;v17705 v17831 v19158 v19677 \
    v19152 v19670 v21140 v21264 v32529 v32564 v32739 v32817 v32714 v32792 v33939 v33990;v17713 v17\
    841 v19173 v19694 v19182 v19704 v21153 v21273 v32542 v32577 v32742 v32820 v32761 v32839 v3396\
    5 v34016;v18341 v22425 v22324 v24407 v27685 v28770 v32327 v32848 v27599 v31665 v28422 v31714 v\
    38817 v38990 v38860 v39081;v18305 v22408 v22279 v24387 v27659 v28736 v32300 v32813 v27573 v316\
    85 v28387 v31725 v38820 v38993 v38863 v39084;v18338 v22427 v22318 v24408 v27677 v28762 v32313 \
    v32834 v27608 v31696 v28431 v31729 v38822 v38995 v38865 v39086;v18326 v22408 v22303 v24387 v27\
    642 v28717 v32273 v32783 v27588 v31685 v28404 v31725 v38818 v38991 v38861 v39082;v18320 v2241\
    5 v22296 v24378 v27666 v28744 v32292 v32804 v27564 v31657 v28377 v31706 v38801 v38988 v38844 v\
    39079"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v17719/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove177 v17850/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove200 v19191/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19719/EN.Certificate.ReplayGluingRows.Block091.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19191/EN.Certificate.ReplayGluingRows.Bl\
    ock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19719/EN.Certificate.ReplayGluin\
    gRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v21163/EN.Certificate.Rep\
    layGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v21274/EN.Certifi\
    cate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32541/EN\
    .Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v\
    32576/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove355 v32741/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove375 v32819/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove386 v32741/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove400 v32819/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove413 v33963/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v34014/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v08417/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v09001/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v10682/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v10915/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v17709/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177 \
    v17836/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move200 v19166/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove227 v19686/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove241 v19169/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove260 v19689/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove273 v21145/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v21268/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v32543/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v32578/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v32744/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v32822/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v32762\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    0 v32840/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove413 v33966/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove426 v34017/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove442;v08464/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove66 v09074/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove120 v10528/EN.Certificate.ReplayGluingRows.Block091.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v10822/EN.Certificate.ReplayGluingRows.Block0\
    91.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155;v17717/EN.Certificate.ReplayGluingRow\
    s.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v17848/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v19190/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19718/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v1918\
    7/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    60 v19715/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove273 v21159/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove293 v21269/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove314 v32536/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove336 v32571/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove357 v32740/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v32818/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v32733/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v32811/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v33957/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v34008/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v08\
    391/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e66 v08969/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove120 v10472/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove149 v10792/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove154;v17705/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove179 v17831/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove202 v19158/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19677/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19152/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19670/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v21140/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v21264/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v3\
    2529/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve336 v32564/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove357 v32739/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove375 v32817/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove386 v32714/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove400 v32792/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v33939/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v33990/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v17713/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178 v17841/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v19173/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19694/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 \
    v19182/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move260 v19704/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove273 v21153/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove293 v21273/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove312 v32542/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove335 v32577/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v32742/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v32820/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v32761/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v32839/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v33965/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove426 v34016\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    2;v18341/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove180 v22425/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove203 v22324/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove228 v24407/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove242 v27685/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove261 v28770/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32327/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v32848/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v27599/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31665/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28422/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v317\
    14/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    387 v38817/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove402 v38990/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove414 v38860/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove429 v39081/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove444;v18305/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove180 v22408/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22279/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v24387/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27659/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28736/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32300/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v3\
    2813/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve315 v27573/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove337 v31685/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove358 v28387/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove376 v31725/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove387 v38820/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v38993/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38863/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v39084/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18338/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22427/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22318/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 \
    v24408/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move242 v27677/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove261 v28762/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove274 v32313/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove294 v32834/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove315 v27608/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31696/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28431/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v31729/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v38822/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v38995/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38865\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    9 v39086/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove444;v18326/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove180 v22408/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove204 v22303/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove228 v24387/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove243 v27642/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28717/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32273/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v32783/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v27588/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31685/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v284\
    04/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    376 v31725/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove388 v38818/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove402 v38991/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove414 v38861/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove429 v39082/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove444;v18320/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22415/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22296/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v24378/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27666/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28744/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v3\
    2292/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve294 v32804/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove315 v27564/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove337 v31657/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove358 v28377/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove376 v31706/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v38801/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v38988/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38844/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v39079/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block091.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block091.Rows016From000

open EN.Certificate.ReplayGluingRows.Block091
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v03267 v03513;v08397 v08975 v10661 v10896;v03202 v03448;v08410 v08994 v1\
    0675 v10908;v03206 v03452;v08356 v08927 v10633 v10882;v08403 v08981 v10668 v10903;v09854 v1308\
    8 v12645 v13354;v09805 v13061 v12592 v13367;v09840 v13104 v12627 v13380;v09826 v13067 v12613 v\
    13373;v09819 v13074 v12606 v13335"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v03267/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove19 v03513/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove35;v08397/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove60 v08975/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10661/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10896/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v03202/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v03448/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v08410/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v08994/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 \
    v10675/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move114 v10908/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove140;v03206/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove22 v03452/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove38;v08356/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove61 v08927/EN.Certificate.ReplayGluingRows.Block091.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove84 v10633/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10882/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v08403/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v08981/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v10668/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v10903/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139;v098\
    54/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    62 v13088/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove85 v12645/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove115 v13354/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove141;v09805/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove62 v13061/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove85 v12592/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13367/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09840/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v13104/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v12627/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v13380/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141;v09826/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v\
    13067/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove85 v12613/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove115 v13373/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove141;v09819/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove62 v13074/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove85 v12606/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove115 v13335/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template40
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template41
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template42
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
    ";;;;;;;;;;;;;;;;;;;;;;;v17706 v17832 v19162 v19681 v19162 v19681 v21142 v21265 v32549 v32584 v\
    32771 v32849 v32771 v32849 v33972 v34023;v08410 v08994 v10507 v10816;v17708 v17835 v19168 v196\
    88 v19165 v19685 v21144 v21267 v32538 v32573 v32757 v32835 v32736 v32814 v33960 v34011;v08356 \
    v08927 v10451 v10771;v17700 v17825 v19154 v19672 v19145 v19662 v21133 v21260 v32531 v32566 v32\
    751 v32829 v32717 v32795 v33942 v33993;v17707 v17833 v19163 v19682 v19164 v19683 v21143 v2126\
    6 v32547 v32582 v32766 v32844 v32769 v32847 v33970 v34021;v18306 v22409 v22280 v24388 v27660 v\
    28737 v32302 v32815 v27569 v31662 v28383 v31711 v38819 v39014 v38862 v39105;v18298 v22404 v222\
    71 v24381 v27654 v28730 v32295 v32807 v27565 v31680 v28378 v31720 v38826 v39026 v38869 v39117;\
    v18304 v22412 v22277 v24389 v27657 v28734 v32297 v32810 v27572 v31686 v28386 v31726 v38828 v39\
    028 v38871 v39119;v18301 v22405 v22274 v24382 v27637 v28711 v32268 v32777 v27567 v31681 v2838\
    0 v31721 v38824 v39019 v38867 v39110;v18300 v22406 v22273 v24374 v27655 v28731 v32287 v32798 v\
    27556 v31654 v28368 v31703 v38803 v39001 v38846 v39092"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v17706/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove177 v17832/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove200 v19162/EN.Certificate.ReplayGluingRows.Block091.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19681/EN.Certificate.ReplayGluingRows.Block091\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v19162/EN.Certificate.ReplayGluingRows.\
    Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v19681/EN.Certificate.ReplayGlu\
    ingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v21142/EN.Certificate.R\
    eplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v21265/EN.Certi\
    ficate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v32549/\
    EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    4 v32584/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove355 v32771/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove375 v32849/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove386 v32771/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove400 v32849/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove413 v33972/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v34023/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;v08410/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v08994/EN.Certificate.ReplayG\
    luingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v10507/EN.Certificate\
    .ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v10816/EN.Cer\
    tificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v1770\
    8/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    79 v17835/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove202 v19168/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove227 v19688/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove241 v19165/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove260 v19685/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove273 v21144/EN.Certificate.ReplayGluingRows.Block091.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v21267/EN.Certificate.ReplayGluingRows.Bloc\
    k091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v32538/EN.Certificate.ReplayGluingR\
    ows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v32573/EN.Certificate.Repla\
    yGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v32757/EN.Certifica\
    te.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v32835/EN.C\
    ertificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v32\
    736/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e400 v32814/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove413 v33960/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove427 v34011/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove443;v08356/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove66 v08927/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove120 v10451/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v10771/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154;v17700/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179 v17825/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v19154/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v19672/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v1\
    9145/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve260 v19662/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove273 v21133/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove293 v21260/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove311 v32531/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove336 v32566/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v32751/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v32829/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove386 v32717/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v32795/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v33942/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v33993/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443;\
    v17707/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move178 v17833/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove201 v19163/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove227 v19682/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove241 v19164/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove260 v19683/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v21143/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove293 v21266/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v32547/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v32582/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v32766/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v32844\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove38\
    6 v32769/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove400 v32847/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove413 v33970/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove427 v34021/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove443;v18306/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove180 v22409/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22280/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v24388/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27660/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28737/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32302/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v328\
    15/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    315 v27569/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove337 v31662/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove358 v28383/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove376 v31711/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove387 v38819/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove401 v39014/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38862/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v39105/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18298/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22404/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22271/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v2\
    4381/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve242 v27654/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove261 v28730/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove274 v32295/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove294 v32807/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove315 v27565/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31680/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28378/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v31720/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v38826/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v39026/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38869/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 \
    v39117/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move444;v18304/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove180 v22412/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove203 v22277/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove228 v24389/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove242 v27657/EN.Certificate.ReplayGluingRows.Block091.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28734/EN.Certificate.ReplayGluingRows.Block09\
    1.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v32297/EN.Certificate.ReplayGluingRows\
    .Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v32810/EN.Certificate.ReplayGl\
    uingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v27572/EN.Certificate.\
    ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31686/EN.Cert\
    ificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28386\
    /EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove37\
    6 v31726/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove387 v38828/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove401 v39028/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove414 v38871/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove428 v39119/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove444;v18301/EN.Certificate.ReplayGluingRows.Block091.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22405/EN.Certificate.ReplayGluingRows.Block\
    091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v22274/EN.Certificate.ReplayGluingRo\
    ws.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228 v24382/EN.Certificate.Replay\
    GluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v27637/EN.Certificat\
    e.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v28711/EN.Ce\
    rtificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v322\
    68/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    294 v32777/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove315 v27567/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove337 v31681/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove358 v28380/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove376 v31721/EN.Certificate.ReplayGluingRows.Block091.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove387 v38824/EN.Certificate.ReplayGluingRows.Block091.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v39019/EN.Certificate.ReplayGluingRows.Blo\
    ck091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v38867/EN.Certificate.ReplayGluing\
    Rows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v39110/EN.Certificate.Repl\
    ayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444;v18300/EN.Certific\
    ate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180 v22406/EN.\
    Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v2\
    2273/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve228 v24374/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove242 v27655/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove261 v28731/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove274 v32287/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove294 v32798/EN.Certificate.ReplayGluingRows.Block091.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove315 v27556/EN.Certificate.ReplayGluingRows.Block091.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v31654/EN.Certificate.ReplayGluingRows.B\
    lock091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28368/EN.Certificate.ReplayGlui\
    ngRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v31703/EN.Certificate.Re\
    playGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove387 v38803/EN.Certif\
    icate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v39001/E\
    N.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 \
    v38846/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move428 v39092/EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove444"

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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template44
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template43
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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
      EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block091.SharedRowsb657caa4c1b7.Templates.Part0001.template45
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

end EN.Certificate.ReplayGluingRows.Block091.Rows016From000
end
